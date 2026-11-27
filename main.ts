// png-squeeze-01: squeeze 1280x720 RGBA screenshots into the smallest lossless PNG.
//
// Pipeline per instance:
//   1. Decode the stored PNG (colour type 6, unfiltered) to RGBA.
//   2. Analyse: palette (<=256 colours), grey, or RGB/RGBA; a single fully
//      transparent value becomes a tRNS key instead of an alpha channel.
//   3. Screen filter candidates (None, Paeth, min-distinct-pairs, per-row brute
//      force) with zlib level 9 and keep the smallest.
//   4. Re-encode the winner with an optimal-parsing deflate (hash-chain matches,
//      shortest-path parse over the token costs, length-limited Huffman per
//      256 KiB block, dynamic vs fixed chosen by size); fall back to zlib 9
//      (default and filtered strategies) and keep the smallest stream.
// Deterministic: fixed work, no clock, no randomness, no environment input.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, constants } from 'node:zlib';

// ---------------------------------------------------------------- PNG basics
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out[at + 4] = type.charCodeAt(0);
    out[at + 5] = type.charCodeAt(1);
    out[at + 6] = type.charCodeAt(2);
    out[at + 7] = type.charCodeAt(3);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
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

// ---------------------------------------------------------------- PNG decode
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, width = 0, height = 0, ct = 0, palette = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0); height = dv.getUint32(4); ct = data[9];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  const bpp = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[ct];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    for (let i = 0; i < stride; i++) {
      const v = raw[src + i];
      let pred = 0;
      if (ft === 1) pred = i >= bpp ? samples[o + i - bpp] : 0;
      else if (ft === 2) pred = y > 0 ? samples[p + i] : 0;
      else if (ft === 3) pred = (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      else if (ft === 4) pred = paeth(i >= bpp ? samples[o + i - bpp] : 0, y > 0 ? samples[p + i] : 0, y > 0 && i >= bpp ? samples[p + i - bpp] : 0);
      samples[o + i] = (v + pred) & 0xff;
    }
  }
  const n = width * height, rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(samples);
  else if (ct === 2) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = 255;
    }
  } else if (ct === 0) {
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[i]; rgba[d + 3] = 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s]; rgba[d + 3] = samples[s + 1];
    }
  } else if (ct === 3) {
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i] * 3;
      rgba[d] = palette[e]; rgba[d + 1] = palette[e + 1]; rgba[d + 2] = palette[e + 2];
      rgba[d + 3] = trns !== null && samples[i] < trns.length ? trns[samples[i]] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------------------------------------------------------------- image analysis
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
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
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// ---------------------------------------------------------------- PNG filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) { for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); }
  else if (type === 2) { for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]); }
  else if (type === 3) { for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1); }
  else { for (let i = 0; i < n; i++) out[i] = cur[i] - paeth(i >= bpp ? cur[i - bpp] : 0, prev === null ? 0 : prev[i], prev !== null && i >= bpp ? prev[i - bpp] : 0); }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
const BRUTE_CONTEXT = 32768;
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  for (let t = 0; t < 5; t++) trial[t][0] = t;
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') {
        cost = 0; stamp++;
        for (let i = 1; i < trial[t].length; i++) {
          const pair = (trial[t][i - 1] << 8) | trial[t][i];
          if (seen[pair] !== stamp) { seen[pair] = stamp; cost++; }
        }
      } else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- optimal deflate
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_BOUNDS = [35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
function lenSymbol(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return lo;
}
function distSymbol(dist) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= dist) lo = mid; else hi = mid - 1; }
  return lo;
}
const DIST_SYM = new Uint8Array(32769);
for (let d = 1; d <= 32768; d++) DIST_SYM[d] = distSymbol(d);
const FIXED_LITLEN_LEN = new Uint8Array(286);
for (let i = 0; i < 144; i++) FIXED_LITLEN_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LITLEN_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LITLEN_LEN[i] = 7;
for (let i = 280; i < 286; i++) FIXED_LITLEN_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

function huffmanLengths(freqs, maxLen) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  const m = syms.length;
  if (m === 0) return lengths;
  if (m === 1) { lengths[syms[0]] = 1; return lengths; }
  syms.sort((a, b) => freqs[a] - freqs[b] || a - b);
  const singletons = syms.map((s) => ({ w: freqs[s], syms: [s] }));
  let cur = singletons;
  for (let level = 1; level < maxLen; level++) {
    const packaged = [];
    for (let i = 0; i + 1 < cur.length; i += 2) {
      packaged.push({ w: cur[i].w + cur[i + 1].w, syms: cur[i].syms.concat(cur[i + 1].syms) });
    }
    if (cur.length % 2 === 1) packaged.push(cur[cur.length - 1]);
    const merged = [];
    let a = 0, b = 0;
    while (a < packaged.length && b < singletons.length) {
      if (packaged[a].w <= singletons[b].w) merged.push(packaged[a++]);
      else merged.push(singletons[b++]);
    }
    while (a < packaged.length) merged.push(packaged[a++]);
    while (b < singletons.length) merged.push(singletons[b++]);
    cur = merged;
  }
  const take = Math.min(2 * m - 2, cur.length);
  const count = new Uint8Array(n);
  for (let i = 0; i < take; i++) for (const s of cur[i].syms) count[s]++;
  for (const s of syms) lengths[s] = count[s] === 0 ? 1 : count[s];
  return lengths;
}
function canonicalCodes(lengths) {
  const n = lengths.length;
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  const blCount = new Uint32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Uint32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len > 0) codes[i] = nextCode[len]++;
  }
  return { codes, maxLen };
}
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(capacity);
    this.pos = 0;
    this.bitbuf = 0;
    this.bitlen = 0;
  }
  grow() {
    const nb = new Uint8Array(this.buf.length * 2);
    nb.set(this.buf.subarray(0, this.pos));
    this.buf = nb;
  }
  write(code, len) {
    this.bitbuf |= code << this.bitlen;
    this.bitlen += len;
    while (this.bitlen >= 8) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitlen -= 8;
    }
  }
  writeRev(code, len) {
    let rev = 0;
    for (let i = 0; i < len; i++) rev = (rev << 1) | ((code >> i) & 1);
    this.write(rev, len);
  }
  align() {
    if (this.bitlen > 0) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf = 0; this.bitlen = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}
function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
function findMatches(data, maxChain = 512, inherit = 100000) {
  const n = data.length;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n);
  const mLen = new Uint16Array(n);
  const mDist = new Uint16Array(n);
  const mLen2 = new Uint16Array(n);
  const mDist2 = new Uint16Array(n);
  let prevLen = 0, prevDist = 0;
  for (let i = 0; i < n - 2; i++) {
    const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & HASH_MASK;
    let bestLen = 0, bestDist = 0;
    let closeLen = 0, closeDist = 0;
    if (prevLen > 1) { bestLen = prevLen - 1; bestDist = prevDist; }
    if (bestLen < inherit) {
      let cand = head[h];
      let chain = 0;
      const maxLen = Math.min(258, n - i);
      const limit = bestLen >= 32 ? 16 : maxChain;
      while (cand >= 0 && chain < limit) {
        const dist = i - cand;
        if (dist > 32768) break;
        if (data[cand] === data[i] && data[cand + 1] === data[i + 1]) {
          const t = bestLen < closeLen ? bestLen : closeLen;
          if (t < 3 || data[cand + t] === data[i + t]) {
            let len = 2;
            while (len < maxLen && data[cand + len] === data[i + len]) len++;
            if (len > bestLen) {
              bestLen = len; bestDist = dist;
              if (len >= 64) break;
            }
            if (dist <= 512 && len > closeLen) { closeLen = len; closeDist = dist; }
          }
        }
        cand = prev[cand];
        chain++;
      }
    }
    if (bestLen >= 3) { mLen[i] = bestLen; mDist[i] = bestDist; }
    if (closeLen >= 3 && closeDist !== bestDist) { mLen2[i] = closeLen; mDist2[i] = closeDist; }
    prevLen = bestLen; prevDist = bestDist;
    prev[i] = head[h];
    head[h] = i;
  }
  return { mLen, mDist, mLen2, mDist2 };
}
function optimalParse(data, start, end, mLen, mDist, mLen2, mDist2, litCost, distCost, fullLengths = true) {
  const n = end - start;
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    const s = lenSymbol(len);
    lenCost[len] = litCost[257 + s] + LEN_EXT[s];
  }
  const dCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) dCost[d] = distCost[DIST_SYM[d]] + DIST_EXT[DIST_SYM[d]];
  const dp = new Float64Array(n + 1).fill(Infinity);
  const choice = new Int32Array(n + 1);
  const choiceDist = new Uint16Array(n + 1);
  dp[0] = 0;
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base === Infinity) continue;
    const lit = base + litCost[data[start + i]];
    if (lit < dp[i + 1]) { dp[i + 1] = lit; choice[i + 1] = 0; }
    for (let opt = 0; opt < 2; opt++) {
      const L = opt === 0 ? mLen[start + i] : mLen2[start + i];
      if (L < 3) continue;
      const d = opt === 0 ? mDist[start + i] : mDist2[start + i];
      const dc = base + dCost[d];
      const maxL = Math.min(L, n - i);
      if (fullLengths) {
        for (let len = 3; len <= maxL; len++) {
          const c = dc + lenCost[len];
          if (c < dp[i + len]) { dp[i + len] = c; choice[i + len] = len; choiceDist[i + len] = d; }
        }
      } else {
        const small = Math.min(maxL, 32);
        for (let len = 3; len <= small; len++) {
          const c = dc + lenCost[len];
          if (c < dp[i + len]) { dp[i + len] = c; choice[i + len] = len; choiceDist[i + len] = d; }
        }
        for (let b = 0; b < LEN_BOUNDS.length; b++) {
          const len = LEN_BOUNDS[b];
          if (len > maxL) break;
          if (len <= 32) continue;
          const c = dc + lenCost[len];
          if (c < dp[i + len]) { dp[i + len] = c; choice[i + len] = len; choiceDist[i + len] = d; }
        }
        if (maxL > 32) {
          const c = dc + lenCost[maxL];
          if (c < dp[i + maxL]) { dp[i + maxL] = c; choice[i + maxL] = maxL; choiceDist[i + maxL] = d; }
        }
      }
    }
  }
  const isMatch = new Uint8Array(n + 1);
  const val = new Uint16Array(n + 1);
  const dist = new Uint16Array(n + 1);
  let i = n;
  const tmpM = new Uint8Array(n + 1);
  const tmpV = new Uint16Array(n + 1);
  const tmpD = new Uint16Array(n + 1);
  let t = 0;
  while (i > 0) {
    const c = choice[i];
    if (c === 0) { tmpM[t] = 0; tmpV[t] = data[start + i - 1]; t++; i--; }
    else { tmpM[t] = 1; tmpV[t] = c; tmpD[t] = choiceDist[i]; t++; i -= c; }
  }
  for (let k = 0; k < t; k++) {
    isMatch[k] = tmpM[t - 1 - k];
    val[k] = tmpV[t - 1 - k];
    dist[k] = tmpD[t - 1 - k];
  }
  return { isMatch, val, dist, count: t };
}
function tokenFreqs(toks) {
  const litFreq = new Uint32Array(286);
  const distFreq = new Uint32Array(30);
  for (let k = 0; k < toks.count; k++) {
    if (toks.isMatch[k] === 0) litFreq[toks.val[k]]++;
    else {
      litFreq[257 + lenSymbol(toks.val[k])]++;
      distFreq[DIST_SYM[toks.dist[k]]]++;
    }
  }
  litFreq[256] = 1;
  return { litFreq, distFreq };
}
function costsFromLengths(lengths, fallback = 15) {
  const c = new Float64Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) c[i] = lengths[i] === 0 ? fallback : lengths[i];
  return c;
}
const CLEN_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function buildDynamicHeader(litLens, distLens) {
  let hlit = 29;
  while (hlit > 0 && litLens[256 + hlit] === 0) hlit--;
  let hdist = 29;
  while (hdist > 0 && distLens[1 + hdist] === 0) hdist--;
  const total = 257 + hlit + hdist + 1;
  const combined = new Uint8Array(total);
  combined.set(litLens.subarray(0, 257 + hlit));
  combined.set(distLens.subarray(0, hdist + 1), 257 + hlit);
  const syms = [];
  let i = 0;
  while (i < total) {
    const v = combined[i];
    let run = 1;
    while (i + run < total && combined[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const t = Math.min(r, 138); syms.push([18, t]); r -= t; }
      if (r >= 3) { syms.push([17, r]); r = 0; }
      while (r > 0) { syms.push([0, 0]); r--; }
    } else {
      syms.push([v, 0]);
      let r = run - 1;
      while (r >= 3) { const t = Math.min(r, 6); syms.push([16, t]); r -= t; }
      while (r > 0) { syms.push([v, 0]); r--; }
    }
    i += run;
  }
  const clenFreq = new Uint32Array(19);
  for (const [s] of syms) clenFreq[s]++;
  const clenLens = huffmanLengths(clenFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clenLens[CLEN_ORDER[hclen - 1]] === 0) hclen--;
  const clenCodes = canonicalCodes(clenLens);
  let bits = 5 + 5 + 4 + 3 * hclen;
  for (const [s] of syms) {
    bits += clenLens[s];
    if (s === 16) bits += 2;
    else if (s === 17) bits += 3;
    else if (s === 18) bits += 7;
  }
  return { hlit, hdist, hclen, syms, clenLens, clenCodes, bits };
}
function emitDynamicHeader(bw, hdr) {
  bw.write(hdr.hlit, 5);
  bw.write(hdr.hdist, 5);
  bw.write(hdr.hclen - 4, 4);
  for (let k = 0; k < hdr.hclen; k++) bw.write(hdr.clenLens[CLEN_ORDER[k]], 3);
  const { codes } = hdr.clenCodes;
  const lens = hdr.clenLens;
  for (const [s, extra] of hdr.syms) {
    bw.writeRev(codes[s], lens[s]);
    if (s === 16) bw.write(extra - 3, 2);
    else if (s === 17) bw.write(extra - 3, 3);
    else if (s === 18) bw.write(extra - 11, 7);
  }
}
function emitTokens(bw, toks, litCodes, litLens, distCodes, distLens) {
  for (let k = 0; k < toks.count; k++) {
    if (toks.isMatch[k] === 0) {
      const v = toks.val[k];
      bw.writeRev(litCodes[v], litLens[v]);
    } else {
      const len = toks.val[k];
      const s = lenSymbol(len);
      bw.writeRev(litCodes[257 + s], litLens[257 + s]);
      if (LEN_EXT[s] > 0) bw.write(len - LEN_BASE[s], LEN_EXT[s]);
      const d = toks.dist[k];
      const ds = DIST_SYM[d];
      bw.writeRev(distCodes[ds], distLens[ds]);
      if (DIST_EXT[ds] > 0) bw.write(d - DIST_BASE[ds], DIST_EXT[ds]);
    }
  }
  bw.writeRev(litCodes[256], litLens[256]);
}
function deflateOptimal(data) {
  const BLOCK = 262144;
  const ITERATIONS = 2;
  const n = data.length;
  const { mLen, mDist, mLen2, mDist2 } = findMatches(data, 512, 100000);
  const bw = new BitWriter(n + 65536);
  bw.buf[0] = 0x78; bw.buf[1] = 0xda; bw.pos = 2;
  const fixedLit = canonicalCodes(FIXED_LITLEN_LEN);
  const fixedDist = canonicalCodes(FIXED_DIST_LEN);
  const fixedLitCost = costsFromLengths(FIXED_LITLEN_LEN, 9);
  const fixedDistCost = costsFromLengths(FIXED_DIST_LEN, 5);
  for (let start = 0; start < n; start += BLOCK) {
    const end = Math.min(start + BLOCK, n);
    const last = end === n;
    let litCost = fixedLitCost;
    let distCost = fixedDistCost;
    let toks = null;
    let litLens = null, distLens = null;
    for (let it = 0; it < ITERATIONS; it++) {
      toks = optimalParse(data, start, end, mLen, mDist, mLen2, mDist2, litCost, distCost, true);
      const { litFreq, distFreq } = tokenFreqs(toks);
      litLens = huffmanLengths(litFreq, 15);
      distLens = huffmanLengths(distFreq, 15);
      litCost = costsFromLengths(litLens);
      distCost = costsFromLengths(distLens);
    }
    const { litFreq, distFreq } = tokenFreqs(toks);
    litLens = huffmanLengths(litFreq, 15);
    distLens = huffmanLengths(distFreq, 15);
    let fixedBits = 3;
    for (let k = 0; k < toks.count; k++) {
      if (toks.isMatch[k] === 0) fixedBits += FIXED_LITLEN_LEN[toks.val[k]];
      else {
        const s = lenSymbol(toks.val[k]);
        fixedBits += FIXED_LITLEN_LEN[257 + s] + LEN_EXT[s];
        const ds = DIST_SYM[toks.dist[k]];
        fixedBits += 5 + DIST_EXT[ds];
      }
    }
    fixedBits += 7;
    const hdr = buildDynamicHeader(litLens, distLens);
    let dynBits = 3 + hdr.bits;
    for (let k = 0; k < toks.count; k++) {
      if (toks.isMatch[k] === 0) dynBits += litLens[toks.val[k]];
      else {
        const s = lenSymbol(toks.val[k]);
        dynBits += litLens[257 + s] + LEN_EXT[s];
        const ds = DIST_SYM[toks.dist[k]];
        dynBits += distLens[ds] + DIST_EXT[ds];
      }
    }
    dynBits += litLens[256];
    bw.write(last ? 1 : 0, 1);
    if (dynBits < fixedBits) {
      bw.write(2, 2);
      emitDynamicHeader(bw, hdr);
      const litCodes = canonicalCodes(litLens);
      const distCodes = canonicalCodes(distLens);
      emitTokens(bw, toks, litCodes.codes, litLens, distCodes.codes, distLens);
    } else {
      bw.write(1, 2);
      emitTokens(bw, toks, fixedLit.codes, FIXED_LITLEN_LEN, fixedDist.codes, FIXED_DIST_LEN);
    }
  }
  bw.align();
  const ad = adler32(data);
  const out = bw.bytes();
  const res = new Uint8Array(out.length + 4);
  res.set(out);
  res[out.length] = (ad >>> 24) & 0xff;
  res[out.length + 1] = (ad >>> 16) & 0xff;
  res[out.length + 2] = (ad >>> 8) & 0xff;
  res[out.length + 3] = ad & 0xff;
  return res;
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const Z9 = { level: 9, memLevel: 9 };
const Z9F = { level: 9, memLevel: 9, strategy: constants.Z_FILTERED };

for (const ent of readdirSync(I, { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : 1))) {
  if (!ent.isDirectory()) continue;
  const id = ent.name;
  const { rgba, width, height } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const forms = formsOf(rgba);
  // Screen form x filter with zlib level 9; keep the smallest.
  let best = null;
  for (const form of forms) {
    const choices = form.colourType === 3 ? [0] : [0, 4, 'pairs', 'brute'];
    for (const choice of choices) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(data, Z9);
      const bytes = z.length + chunkBytes(form);
      if (best === null || bytes < best.bytes) best = { bytes, form, data, z };
    }
  }
  // Re-encode the winner with the optimal deflate; keep the smallest of the
  // optimal stream, zlib level 9 default, and zlib level 9 filtered.
  let idat = deflateOptimal(best.data);
  const zf = deflateSync(best.data, Z9F);
  if (zf.length < idat.length) idat = zf;
  if (best.z.length < idat.length) idat = best.z;
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), pngOf(chunks));
}
