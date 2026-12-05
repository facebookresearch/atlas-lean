/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# WebP canvas size

RFC 9649 §2.4 to §2.7 and §3.4, with the VP8 key-frame header of RFC 6386 §9.1 and the checks
RFC 6386's reference decoder (§20.4) makes on it: the canvas width and height a reader learns
from a WebP file's first chunk. RFC 9649 §2.5: "Note that the VP8 frame header contains the VP8
frame width and height. That is assumed to be the width and height of the canvas."
-/

namespace OracleReuse.WebP

/-- The little-endian unsigned value of an octet string. -/
def le : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * le bs

/-- `'RIFF'`. -/
def riff : List UInt8 := [0x52, 0x49, 0x46, 0x46]
/-- `'WEBP'`. -/
def webp : List UInt8 := [0x57, 0x45, 0x42, 0x50]
/-- `'VP8 '`, whose fourth character is a space. -/
def vp8 : List UInt8 := [0x56, 0x50, 0x38, 0x20]
/-- `'VP8L'`. -/
def vp8l : List UInt8 := [0x56, 0x50, 0x38, 0x4c]
/-- `'VP8X'`. -/
def vp8x : List UInt8 := [0x56, 0x50, 0x38, 0x58]

/-- RFC 6386 §9.1 and §19.1, for the VP8 data of a `'VP8 '` chunk: a little-endian 3-octet frame
tag whose low bit is 0 for a key frame and whose next 3 bits are the version, the start code
`9d 01 2a`, then two little-endian 16-bit fields each holding a 2-bit scale above a 14-bit width
or height. The version must be at most 3 and the width and height positive.

RFC 6386 §1: "If there are any conflicts between this narrative and the reference source code,
the reference source code should be considered correct. The bitstream is defined by the
reference source code and not this narrative." The reference decoder (§20.4, `dixie.c`) refuses
these headers:
- `vp8_parse_frame_header`, after reading the 14-bit `kf.w` and `kf.h`:
  `if (!hdr->kf.w || !hdr->kf.h) return VPX_CODEC_UNSUP_BITSTREAM;`, so a zero width or height
  is refused, whatever the scale bits;
- `decode_frame`: `if (ctx->frame_hdr.is_experimental)` raises "Experimental bitstreams not
  supported.", where `is_experimental` is bit 3 of the tag, the high bit of the version. §9.1:
  "0 - 3 are defined as four different profiles"; other values are for future variants.

Not checked: what needs more than these ten octets (the first partition size against the frame
size, which needs the chunk size; the fields inside the first partition), and the show-frame
bit, on which the reference decoder refuses nothing. -/
def vp8Size : List UInt8 → Option (Nat × Nat)
  | t0 :: _ :: _ :: s0 :: s1 :: s2 :: w0 :: w1 :: h0 :: h1 :: _ =>
    if t0.toNat % 2 = 0 ∧ t0.toNat / 2 % 8 ≤ 3 ∧ s0 = 0x9d ∧ s1 = 0x01 ∧ s2 = 0x2a ∧
        0 < le [w0, w1] % 2 ^ 14 ∧ 0 < le [h0, h1] % 2 ^ 14 then
      some (le [w0, w1] % 2 ^ 14, le [h0, h1] % 2 ^ 14)
    else none
  | _ => none

/-- RFC 9649 §3.4, for the payload of a `'VP8L'` chunk: the signature `0x2f`, then, in a
little-endian 32-bit field, 14 bits of width − 1, 14 bits of height − 1, the alpha hint, and a
3-bit version that must be 0. -/
def vp8lSize : List UInt8 → Option (Nat × Nat)
  | sig :: b0 :: b1 :: b2 :: b3 :: _ =>
    if sig = 0x2f ∧ le [b0, b1, b2, b3] / 2 ^ 29 = 0 then
      some (le [b0, b1, b2, b3] % 2 ^ 14 + 1, le [b0, b1, b2, b3] / 2 ^ 14 % 2 ^ 14 + 1)
    else none
  | _ => none

/-- RFC 9649 §2.7, for the payload of a `'VP8X'` chunk: an octet of flags and 24 reserved bits,
then 24 bits each of canvas width − 1 and canvas height − 1. The product of width and height
must be at most `2 ^ 32 - 1`. -/
def vp8xSize : List UInt8 → Option (Nat × Nat)
  | _ :: _ :: _ :: _ :: w0 :: w1 :: w2 :: h0 :: h1 :: h2 :: _ =>
    if (le [w0, w1, w2] + 1) * (le [h0, h1, h2] + 1) ≤ 2 ^ 32 - 1 then
      some (le [w0, w1, w2] + 1, le [h0, h1, h2] + 1)
    else none
  | _ => none

/-- The canvas size of a WebP file (§2.4): `'RIFF'`, a 4-octet file size, `'WEBP'`, then the
first chunk, whose FourCC and 4-octet size precede its payload. The file and chunk sizes are not
checked: the size depends only on the octets read here. -/
def canvasSize (file : List UInt8) : Option (Nat × Nat) :=
  if file.take 4 = riff ∧ (file.drop 8).take 4 = webp then
    if (file.drop 12).take 4 = vp8 then vp8Size (file.drop 20)
    else if (file.drop 12).take 4 = vp8l then vp8lSize (file.drop 20)
    else if (file.drop 12).take 4 = vp8x then vp8xSize (file.drop 20)
    else none
  else none

end OracleReuse.WebP
