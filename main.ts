// png-squeeze-01-run-20261127 — FIX v2: fast lossless PNG re-encoder.
//
// Strategy (written from scratch for this entry):
//   decode the stored RGBA input, reduce the colour form (palette <=256 colours,
//   grey / grey+alpha, RGB / RGBA, tRNS key when a single transparent value
//   exists), choose filters per row from a small screened set (fixed 0/1/2/4,
//   per-row minimum signed sum, per-row fewest distinct byte pairs, per-row
//   brute force scored by a short zlib run with the 32 KiB written before it),
//   screen every candidate with zlib level 6, then re-encode the two best
//   candidates four ways — zlib level 9 (memLevel 8 and 9) and segmented
//   level 9 (a Z_SYNC_FLUSH every 256 KiB, default and filtered strategies,
//   so each chunk gets a Huffman table fitted to its own region) — and keep
//   the smallest. Everything is a fixed amount of work per image: no clock,
//   no randomness, no environment input, so two runs write identical bytes.
//   Only Node built-ins are used.

import { inflateSync, deflateSync, createDeflate, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const WIDTH = 1280;
const HEIGHT = 720;
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------- PNG codec
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function chunkBytes(type, data) {
  const out = new Uint8Array(12 + data.length);
  const v = new DataView(out.buffer);
  v.setUint32(0, data.length);
  out[4] = type.charCodeAt(0);
  out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2);
  out[7] = type.charCodeAt(3);
  out.set(data, 8);
  v.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}

function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    out.set(chunkBytes(type, data), at);
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ------------------------------------------------------- input decode (RGBA)
// The input is a stored PNG, colour type 6, 8-bit. Unfiltering handles all
// five filter types so a non-zero filter byte would still decode exactly.
function decodeInput(bytes) {
  if (bytes.length < 8 || SIG.some((b, i) => bytes[i] !== b)) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = -1;
  const idat = [];
  while (at + 12 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      colourType = data[9];
      if (data[8] !== 8 || colourType !== 6) throw new Error('input is not 8-bit RGBA');
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    at += 12 + len;
  }
  let total = 0;
  for (const c of idat) total += c.length;
  const joined = new Uint8Array(total);
  let o = 0;
  for (const c of idat) {
    joined.set(c, o);
    o += c.length;
  }
  const raw = inflateSync(joined);
  const stride = width * 4;
  if (raw.length !== height * (stride + 1)) throw new Error('unexpected inflated size');
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const cur = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    const out = rgba.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : rgba.subarray((y - 1) * stride, y * stride);
    if (f === 0) {
      out.set(cur);
    } else if (f === 1) {
      for (let i = 0; i < stride; i++) out[i] = cur[i] + (i >= 4 ? out[i - 4] : 0);
    } else if (f === 2) {
      for (let i = 0; i < stride; i++) out[i] = cur[i] + (prev === null ? 0 : prev[i]);
    } else if (f === 3) {
      for (let i = 0; i < stride; i++) {
        out[i] = cur[i] + (((i >= 4 ? out[i - 4] : 0) + (prev === null ? 0 : prev[i])) >> 1);
      }
    } else if (f === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= 4 ? out[i - 4] : 0;
        const b = prev === null ? 0 : prev[i];
        const c = prev !== null && i >= 4 ? prev[i - 4] : 0;
        const p = a + b - c;
        const pa = p > a ? p - a : a - p;
        const pb = p > b ? p - b : b - p;
        const pc = p > c ? p - c : c - p;
        out[i] = cur[i] + (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
      }
    } else {
      throw new Error('bad filter byte ' + f);
    }
  }
  return { rgba, width, height };
}

// ------------------------------------------------------------------ analysis
// One pass: opaque / grey flags and the colour histogram (capped at 257, so
// a palette form is only built when the image truly has at most 256 colours).
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  return { opaque, grey, counts: many ? null : counts };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every non-opaque pixel is that exact value at
// alpha 0, and no opaque pixel has the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// Palette form: transparent entries first (by alpha), then by `order`
// ('count' = most frequent first, 'luminance' = darkest first).
function paletteForm(rgba, counts, order) {
  const cols = [...counts.entries()].map(([word, count]) => {
    const b = new Uint8Array(Uint32Array.of(word).buffer);
    return { r: b[0], g: b[1], b: b[2], a: b[3], word, count };
  });
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  cols.sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(cols.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(cols.length * 3);
  let transparent = 0;
  cols.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(cols.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

// ------------------------------------------------------------------- filters
// Filter one row of `cur` (stride samples, bpp bytes a pixel) against `prev`
// (the row above, or null) into out.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      const p = a + b - c;
      const pa = p > a ? p - a : a - p;
      const pb = p > b ? p - b : b - p;
      const pc = p > c ? p - c : c - p;
      out[i] = cur[i] - (pa <= pb && pa <= pc ? a : pb <= pc ? b : c);
    }
  }
}

// Per-row filter choice by minimum sum of |signed byte|, computed for all
// five filters in a single fused pass (no trial buffers).
function bestTypeMinsum(cur, prev, bpp) {
  const n = cur.length;
  let s0 = 0;
  let s1 = 0;
  let s2 = 0;
  let s3 = 0;
  let s4 = 0;
  for (let i = 0; i < n; i++) {
    const x = cur[i];
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    let v;
    v = x;
    s0 += v < 128 ? v : 256 - v;
    v = (x - a) & 255;
    s1 += v < 128 ? v : 256 - v;
    v = (x - b) & 255;
    s2 += v < 128 ? v : 256 - v;
    v = (x - ((a + b) >> 1)) & 255;
    s3 += v < 128 ? v : 256 - v;
    const p = a + b - c;
    const pa = p > a ? p - a : a - p;
    const pb = p > b ? p - b : b - p;
    const pc = p > c ? p - c : c - p;
    v = (x - (pa <= pb && pa <= pc ? a : pb <= pc ? b : c)) & 255;
    s4 += v < 128 ? v : 256 - v;
  }
  let best = 0;
  let bs = s0;
  if (s1 < bs) {
    bs = s1;
    best = 1;
  }
  if (s2 < bs) {
    bs = s2;
    best = 2;
  }
  if (s3 < bs) {
    bs = s3;
    best = 3;
  }
  if (s4 < bs) {
    bs = s4;
    best = 4;
  }
  return best;
}

// Per-row filter choice by fewest distinct neighbouring byte pairs, fused
// into one pass over the row. `seen`/`stampBase` are scratch reused across
// rows; the stamp advances by 5 per row (one slot per filter type).
function bestTypePairs(cur, prev, bpp, seen, stampBase) {
  const n = cur.length;
  let c0 = 0;
  let c1 = 0;
  let c2 = 0;
  let c3 = 0;
  let c4 = 0;
  let p0 = -1;
  let p1 = -1;
  let p2 = -1;
  let p3 = -1;
  let p4 = -1;
  const t0 = stampBase;
  const t1 = stampBase + 1;
  const t2 = stampBase + 2;
  const t3 = stampBase + 3;
  const t4 = stampBase + 4;
  for (let i = 0; i < n; i++) {
    const x = cur[i];
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    const p = a + b - c;
    const pa = p > a ? p - a : a - p;
    const pb = p > b ? p - b : b - p;
    const pc = p > c ? p - c : c - p;
    const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
    let v;
    v = x;
    if (p0 >= 0) {
      const pair = (p0 << 8) | v;
      if (seen[pair] !== t0) {
        seen[pair] = t0;
        c0++;
      }
    }
    p0 = v;
    v = (x - a) & 255;
    if (p1 >= 0) {
      const pair = (p1 << 8) | v;
      if (seen[pair] !== t1) {
        seen[pair] = t1;
        c1++;
      }
    }
    p1 = v;
    v = (x - b) & 255;
    if (p2 >= 0) {
      const pair = (p2 << 8) | v;
      if (seen[pair] !== t2) {
        seen[pair] = t2;
        c2++;
      }
    }
    p2 = v;
    v = (x - ((a + b) >> 1)) & 255;
    if (p3 >= 0) {
      const pair = (p3 << 8) | v;
      if (seen[pair] !== t3) {
        seen[pair] = t3;
        c3++;
      }
    }
    p3 = v;
    v = (x - pr) & 255;
    if (p4 >= 0) {
      const pair = (p4 << 8) | v;
      if (seen[pair] !== t4) {
        seen[pair] = t4;
        c4++;
      }
    }
    p4 = v;
  }
  let best = 0;
  let bc = c0;
  if (c1 < bc) {
    bc = c1;
    best = 1;
  }
  if (c2 < bc) {
    bc = c2;
    best = 2;
  }
  if (c3 < bc) {
    bc = c3;
    best = 3;
  }
  if (c4 < bc) {
    bc = c4;
    best = 4;
  }
  return best;
}

// Filter a whole image by `choice`: a fixed type, 'minsum', 'pairs', or
// 'brute' (each row's five trials compressed at level 6 after the 32 KiB
// written before it, the smallest kept).
const BRUTE_LEVEL = 6;
const BRUTE_CONTEXT = 32768;

function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  let trial = null;
  if (choice === 'brute') {
    trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    let type;
    if (choice === 'minsum') {
      type = bestTypeMinsum(cur, prev, bpp);
    } else if (choice === 'pairs') {
      stamp += 5;
      type = bestTypePairs(cur, prev, bpp, seen, stamp);
    } else if (choice === 'brute') {
      const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
      let best = Infinity;
      type = 0;
      for (let t = 0; t < 5; t++) {
        trial[t][0] = t;
        filterRow(t, cur, prev, bpp, trial[t].subarray(1));
        const cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
        if (cost < best) {
          best = cost;
          type = t;
        }
      }
      raw[at] = type;
      raw.set(trial[type].subarray(1), at + 1);
      continue;
    } else {
      type = choice;
    }
    raw[at] = type;
    filterRow(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}

// ------------------------------------------------------------------ screening
const SCREEN = { level: 6, memLevel: 8 };

// Segmented deflate: one zlib stream, but a Z_SYNC_FLUSH every SEG_CHUNK
// bytes, so each chunk gets a fresh Huffman table fitted to its own local
// statistics (screenshots change character across regions: flat areas, text,
// photo patches). A fixed chunk size keeps the flush points — and therefore
// the bytes — identical on every run. Driven through the streaming API and
// awaited; the bytes depend only on the input, the options and the flush
// points, never on scheduling.
const SEG_CHUNK = 262144;

function deflateSegmented(raw, strategy) {
  return new Promise((resolve, reject) => {
    const d = createDeflate({ level: 9, memLevel: 8, strategy });
    const out = [];
    d.on('data', (c) => out.push(c));
    d.on('error', reject);
    d.on('end', () => resolve(Buffer.concat(out)));
    let pos = 0;
    const step = () => {
      if (pos >= raw.length) {
        d.end();
        return;
      }
      const end = Math.min(raw.length, pos + SEG_CHUNK);
      d.write(raw.subarray(pos, end));
      pos = end;
      if (pos < raw.length) d.flush(constants.Z_SYNC_FLUSH, step);
      else d.end();
    };
    step();
  });
}

const FINAL_SINGLE = [
  { level: 9, memLevel: 9 },
  { level: 9, memLevel: 8 },
];

function chunkExtra(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// The forms an image can be written in, each with the filter choices it is
// screened with. A palette (<=256 colours) is tried by count and by
// luminance; a palette of a non-grey image holds it in a third of the bytes
// of RGB or less, so its RGB/RGBA form is not tried. A grey image is tried
// as a palette too, and as grey / grey+alpha with a tRNS key when one exists.
function formsOf(rgba) {
  const { opaque, grey, counts } = analyse(rgba);
  const forms = [];
  if (counts !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, counts, order);
      forms.push({ ...p, filters: order === 'count' ? [0] : [0, 'minsum'] });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({
    colourType: ct,
    bpp,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
  });
  return forms;
}

// Compress one image: screen every form x filter choice at zlib level 6,
// keep the two smallest, re-encode those four ways (zlib level 9 at memLevel
// 9 and 8, and segmented level 9 with the default and the filtered strategy)
// and keep the smallest stream. Returns the finished PNG bytes.
async function squeeze(rgba, width, height) {
  const forms = formsOf(rgba);
  let first = null;
  let second = null;
  for (const form of forms) {
    const extra = chunkExtra(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const bytes = deflateSync(data, SCREEN).length + extra;
      const cand = { form, data, bytes };
      if (first === null || bytes < first.bytes) {
        second = first;
        first = cand;
      } else if (second === null || bytes < second.bytes) {
        second = cand;
      }
    }
  }
  let best = null;
  for (const cand of [first, second]) {
    if (cand === null) continue;
    const extra = chunkExtra(cand.form);
    for (const opt of FINAL_SINGLE) {
      const z = deflateSync(cand.data, opt);
      if (best === null || z.length + extra < best.bytes) {
        best = { form: cand.form, zlib: z, bytes: z.length + extra };
      }
    }
    for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
      const z = await deflateSegmented(cand.data, strategy);
      if (z.length + extra < best.bytes) {
        best = { form: cand.form, zlib: z, bytes: z.length + extra };
      }
    }
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------------- main
for (const id of readdirSync(IN_DIR).sort()) {
  const { rgba, width, height } = decodeInput(new Uint8Array(readFileSync(join(IN_DIR, id, 'image.png'))));
  const png = await squeeze(rgba, width, height);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'image.png'), png);
}
