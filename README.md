# png-squeeze-01

Lossless PNG recompression for 1280x720 RGBA screenshots. For each instance it
decodes the PNG to RGBA, then picks the smallest lossy-free representation:

- **Colour reduction**: <=256 colours become a palette (colour type 3, with tRNS
  when alpha varies); all-grey pixels become colour type 0 (or 4 with alpha); a
  single fully-transparent value becomes a tRNS key instead of an alpha channel.
- **Filter choice**: per row, None / Paeth / min-distinct-pairs / per-row brute
  force are screened with zlib level 9 and the smallest is kept.
- **Deflate**: the winner is re-encoded with a from-scratch optimal-parsing
  deflate (hash-chain matches, shortest-path parse, length-limited Huffman per
  256 KiB block, dynamic vs fixed block chosen by size); zlib level 9 (default
  and filtered strategies) is also tried and the smallest stream wins.

Output is byte-exact per pixel, uses only IHDR / PLTE / tRNS / IDAT / IEND
chunks, bit depth 8, non-interlaced, one zlib stream, and is deterministic
(two runs produce identical bytes).

## Score

Per instance: `1000 * (floor - bytes) / (floor - target)`, clamped to 0-1000,
where `floor = 2 * scale_bytes` and `target = scale_bytes / 2` (scale = the
competition's reference compressor). Total score is `1000 * mean(points)` over
the 8 instances (max 1,000,000). A reward requires beating the house baseline
(fixed-Paeth, RGBA only) on the scored set.

Practice set (1 CPU): score 727,999 (baseline 420,399), ~40 s for 8 instances.
