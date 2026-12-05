/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9649Webp.Fresco

/-!
# Fresco's WebP reader against RFC 9649
-/

namespace OracleReuse.WebP.Fresco

open OracleReuse.WebP

/-- The first octets of a file whose first chunk is `fourcc` with `payload`: a header prefix, not a
complete file. The RIFF and chunk size fields are fixed and not checked against the length. -/
def file (fourcc payload : List UInt8) : List UInt8 :=
  riff ++ [0x24, 0, 0, 0] ++ webp ++ fourcc ++ [0x18, 0, 0, 0] ++ payload

/-- The header prefix of a lossy key frame of 400 × 300. -/
def lossy : List UInt8 := file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]
/-- The header prefix of a lossless image of 400 × 300, version 0. -/
def lossless : List UInt8 := file vp8l [0x2f, 0x8f, 0xc1, 0x4a, 0x00]
/-- The header prefix of an extended file with a 400 × 300 canvas (no image chunk follows). -/
def extended : List UInt8 :=
  file vp8x [0x10, 0, 0, 0, 0x8f, 0x01, 0x00, 0x2b, 0x01, 0x00]

/-- Fresco and the reference read the same size from the header prefix of each kind. -/
theorem agrees :
    (getSize lossy = some (400, 300) ∧ canvasSize lossy = some (400, 300)) ∧
    (getSize lossless = some (400, 300) ∧ canvasSize lossless = some (400, 300)) ∧
    (getSize extended = some (400, 300) ∧ canvasSize extended = some (400, 300)) := by
  decide

/-- The lossy and extended header prefixes followed by `2 ^ 20` zero octets. `decide` evaluates
both readers on them only because each reads a bounded prefix: with a `skip` that measured the
whole buffer, this proof exceeds the maximum recursion depth. -/
theorem long_input :
    (getSize (lossy ++ List.replicate (2 ^ 20) 0) = some (400, 300) ∧
      canvasSize (lossy ++ List.replicate (2 ^ 20) 0) = some (400, 300)) ∧
    (getSize (extended ++ List.replicate (2 ^ 20) 0) = some (400, 300) ∧
      canvasSize (extended ++ List.replicate (2 ^ 20) 0) = some (400, 300)) := by
  decide

/-- Where Fresco and RFC 9649 differ:
1. W1: Fresco keeps the 2-bit VP8 scale in the width and height.
2. W2: it does not read the VP8 frame tag, so it accepts an interframe and a version above 3.
3. W3: it does not reject a nonzero VP8L version.
4. W4: past the end of the stream each one-octet read gives 255, so a cut-short header yields a
   size: 16777216 × 16777216 for `'VP8X'`, 65535 × 65535 for `'VP8 '` and 16384 × 16384 for
   `'VP8L'`.
5. W5: it does not reject a canvas of more than `2 ^ 32 - 1` pixels.
6. W6: it does not reject a zero VP8 width or height: width octets `00 00` and height octets
   `01 00` give 0 × 1. -/
theorem divergences :
    (getSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x01, 0x40, 0x02, 0x80]) =
        some (16385, 32770) ∧
      canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x01, 0x40, 0x02, 0x80]) =
        some (1, 2)) ∧
    (getSize (file vp8 [0x11, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]) =
        some (400, 300) ∧
      canvasSize (file vp8 [0x11, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]) = none) ∧
    (getSize (file vp8 [0x18, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]) =
        some (400, 300) ∧
      canvasSize (file vp8 [0x18, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]) = none) ∧
    (getSize (file vp8l [0x2f, 0x8f, 0xc1, 0x4a, 0x20]) = some (400, 300) ∧
      canvasSize (file vp8l [0x2f, 0x8f, 0xc1, 0x4a, 0x20]) = none) ∧
    (getSize (file vp8x []) = some (16777216, 16777216) ∧ canvasSize (file vp8x []) = none) ∧
    (getSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a]) = some (65535, 65535) ∧
      canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a]) = none) ∧
    (getSize (file vp8l [0x2f]) = some (16384, 16384) ∧ canvasSize (file vp8l [0x2f]) = none) ∧
    (getSize (file vp8x [0x10, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) =
        some (16777216, 16777216) ∧
      canvasSize (file vp8x [0x10, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = none) ∧
    (getSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x00, 0x00, 0x01, 0x00]) =
        some (0, 1) ∧
      canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x00, 0x00, 0x01, 0x00]) =
        none) := by
  decide


/-! ## Complete headers

For a file whose first chunk's header is present in full, Fresco's result and the reference's
are given exactly, whatever the RIFF and chunk sizes and whatever follows. -/

theorem or_shift {a b i : Nat} (hb : b < 2 ^ i) : a <<< i ||| b = a * 2 ^ i + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

theorem bytes2 {x y : Nat} (hy : y < 256) : x <<< 8 ||| y = x * 256 + y :=
  or_shift (i := 8) hy

theorem bytes3 {x y z : Nat} (hy : y < 256) (hz : z < 256) :
    x <<< 16 ||| y <<< 8 ||| z = x * 65536 + y * 256 + z := by
  have h1 : x <<< 16 ||| y <<< 8 = (x * 256 + y) <<< 8 := by
    rw [or_shift (i := 16) (by rw [Nat.shiftLeft_eq]; show y * 256 < 65536; omega),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show x * 65536 + y * 256 = (x * 256 + y) * 256
    omega
  rw [h1, or_shift (i := 8) hz]
  show (x * 256 + y) * 256 + z = _
  omega

theorem masks : ∀ n : Fin 256, n.val &&& 0x3F = n.val % 64 ∧ n.val &&& 0x0F = n.val % 16 ∧
    (n.val &&& 0xC0) >>> 6 = n.val / 64 := by
  decide +kernel

theorem le2 (a b : UInt8) : (b.toNat <<< 8 ||| a.toNat) = le [a, b] := by
  rw [bytes2 a.toNat_lt]
  simp only [le]
  omega

theorem le3 (a b c : UInt8) : (c.toNat <<< 16 ||| b.toNat <<< 8 ||| a.toNat) = le [a, b, c] := by
  rw [bytes3 b.toNat_lt a.toNat_lt]
  simp only [le]
  omega

/-- A lossy file: Fresco returns both 16-bit fields whole. -/
theorem getSize_vp8 (s0 s1 s2 s3 c0 c1 c2 c3 t0 t1 t2 w0 w1 h0 h1 : UInt8) (rest : List UInt8) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8 ++ [c0, c1, c2, c3] ++
      t0 :: t1 :: t2 :: 0x9d :: 0x01 :: 0x2a :: w0 :: w1 :: h0 :: h1 :: rest) =
      some (le [w0, w1], le [h0, h1]) := by
  have h : getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8 ++ [c0, c1, c2, c3] ++
      t0 :: t1 :: t2 :: 0x9d :: 0x01 :: 0x2a :: w0 :: w1 :: h0 :: h1 :: rest) =
      some (w1.toNat <<< 8 ||| w0.toNat, h1.toNat <<< 8 ||| h0.toNat) := by
    simp [getSize, readBuffer, nextByte, skipInt, skip, vp8Dimension, get2BytesAsInt, riff, webp,
      vp8]
  rw [h, le2, le2]

/-- A lossy file: the reference requires a key frame of version at most 3 and keeps 14 bits of
each field, which must be positive. -/
theorem canvasSize_vp8 (s0 s1 s2 s3 c0 c1 c2 c3 t0 t1 t2 w0 w1 h0 h1 : UInt8)
    (rest : List UInt8) :
    canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8 ++ [c0, c1, c2, c3] ++
      t0 :: t1 :: t2 :: 0x9d :: 0x01 :: 0x2a :: w0 :: w1 :: h0 :: h1 :: rest) =
      if t0.toNat % 2 = 0 ∧ t0.toNat / 2 % 8 ≤ 3 ∧ 0 < le [w0, w1] % 2 ^ 14 ∧
          0 < le [h0, h1] % 2 ^ 14 then
        some (le [w0, w1] % 2 ^ 14, le [h0, h1] % 2 ^ 14)
      else none := by
  simp [canvasSize, vp8Size, riff, webp, vp8]

/-- On a complete lossy header, Fresco agrees with the reference exactly when the frame tag
marks a key frame of version at most 3 and each 16-bit size field holds scale 0 and a positive
width or height, that is, lies strictly between 0 and `2 ^ 14` (W1, W2, W6). -/
theorem vp8_agrees_iff (s0 s1 s2 s3 c0 c1 c2 c3 t0 t1 t2 w0 w1 h0 h1 : UInt8)
    (rest : List UInt8) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8 ++ [c0, c1, c2, c3] ++
        t0 :: t1 :: t2 :: 0x9d :: 0x01 :: 0x2a :: w0 :: w1 :: h0 :: h1 :: rest) =
      canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8 ++ [c0, c1, c2, c3] ++
        t0 :: t1 :: t2 :: 0x9d :: 0x01 :: 0x2a :: w0 :: w1 :: h0 :: h1 :: rest) ↔
      t0.toNat % 2 = 0 ∧ t0.toNat / 2 % 8 ≤ 3 ∧ 0 < le [w0, w1] ∧ le [w0, w1] < 2 ^ 14 ∧
        0 < le [h0, h1] ∧ le [h0, h1] < 2 ^ 14 := by
  rw [getSize_vp8, canvasSize_vp8]
  split
  · next h =>
    obtain ⟨hk, hv, hw0, hh0⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro ⟨hw, hh⟩
      exact ⟨hk, hv, by omega, by omega, by omega, by omega⟩
    · intro ⟨_, _, _, hw, _, hh⟩
      exact ⟨(Nat.mod_eq_of_lt hw).symm, (Nat.mod_eq_of_lt hh).symm⟩
  · next h =>
    simp only [reduceCtorEq, false_iff]
    intro ⟨hk, hv, hw0, hw, hh0, hh⟩
    exact h ⟨hk, hv, by rwa [Nat.mod_eq_of_lt hw], by rwa [Nat.mod_eq_of_lt hh]⟩

/-- A lossless file: Fresco returns both 14-bit fields plus one. -/
theorem getSize_vp8l (s0 s1 s2 s3 c0 c1 c2 c3 b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8l ++ [c0, c1, c2, c3] ++
      0x2f :: b0 :: b1 :: b2 :: b3 :: rest) =
      some (le [b0, b1, b2, b3] % 2 ^ 14 + 1, le [b0, b1, b2, b3] / 2 ^ 14 % 2 ^ 14 + 1) := by
  have h : getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8l ++ [c0, c1, c2, c3] ++
      0x2f :: b0 :: b1 :: b2 :: b3 :: rest) =
      some (((b1.toNat &&& 0x3F) <<< 8 ||| b0.toNat) + 1,
        (((b3.toNat &&& 0x0F) <<< 10 ||| b2.toNat <<< 2) ||| (b1.toNat &&& 0xC0) >>> 6) + 1) := by
    simp [getSize, readBuffer, nextByte, skipInt, vp8lDimension, riff, webp, vp8, vp8l]
  have m1 := masks ⟨b1.toNat, b1.toNat_lt⟩
  have m3 := masks ⟨b3.toNat, b3.toNat_lt⟩
  have hb0 := b0.toNat_lt
  have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt
  have hb3 := b3.toNat_lt
  simp only at m1 m3
  have hw : ((b1.toNat &&& 0x3F) <<< 8 ||| b0.toNat) = le [b0, b1, b2, b3] % 2 ^ 14 := by
    rw [m1.1, bytes2 hb0]
    simp only [le]
    omega
  have hh : (((b3.toNat &&& 0x0F) <<< 10 ||| b2.toNat <<< 2) ||| (b1.toNat &&& 0xC0) >>> 6) =
      le [b0, b1, b2, b3] / 2 ^ 14 % 2 ^ 14 := by
    rw [m3.2.1, m1.2.2, or_shift (i := 10) (by rw [Nat.shiftLeft_eq]; show b2.toNat * 4 < 1024; omega),
      Nat.shiftLeft_eq, show b3.toNat % 16 * 2 ^ 10 + b2.toNat * 2 ^ 2 =
        (b3.toNat % 16 * 256 + b2.toNat) <<< 2 by rw [Nat.shiftLeft_eq]; omega,
      or_shift (i := 2) (by show b1.toNat / 64 < 4; omega)]
    simp only [le]
    omega
  rw [h, hw, hh]

/-- A lossless file: the reference also requires version 0. -/
theorem canvasSize_vp8l (s0 s1 s2 s3 c0 c1 c2 c3 b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8l ++ [c0, c1, c2, c3] ++
      0x2f :: b0 :: b1 :: b2 :: b3 :: rest) =
      if le [b0, b1, b2, b3] / 2 ^ 29 = 0 then
        some (le [b0, b1, b2, b3] % 2 ^ 14 + 1, le [b0, b1, b2, b3] / 2 ^ 14 % 2 ^ 14 + 1)
      else none := by
  simp [canvasSize, vp8lSize, riff, webp, vp8, vp8l]

/-- An extended file: Fresco returns both 24-bit fields plus one. -/
theorem getSize_vp8x (s0 s1 s2 s3 c0 c1 c2 c3 fl r0 r1 r2 w0 w1 w2 h0 h1 h2 : UInt8)
    (rest : List UInt8) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8x ++ [c0, c1, c2, c3] ++
      fl :: r0 :: r1 :: r2 :: w0 :: w1 :: w2 :: h0 :: h1 :: h2 :: rest) =
      some (le [w0, w1, w2] + 1, le [h0, h1, h2] + 1) := by
  have h : getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8x ++ [c0, c1, c2, c3] ++
      fl :: r0 :: r1 :: r2 :: w0 :: w1 :: w2 :: h0 :: h1 :: h2 :: rest) =
      some ((w2.toNat <<< 16 ||| w1.toNat <<< 8 ||| w0.toNat) + 1,
        (h2.toNat <<< 16 ||| h1.toNat <<< 8 ||| h0.toNat) + 1) := by
    simp [getSize, readBuffer, nextByte, skipInt, skip, vp8xDimension, read3Bytes, riff, webp, vp8,
      vp8l, vp8x]
  rw [h, le3, le3]

/-- An extended file: the reference also bounds the canvas at `2 ^ 32 - 1` pixels. -/
theorem canvasSize_vp8x (s0 s1 s2 s3 c0 c1 c2 c3 fl r0 r1 r2 w0 w1 w2 h0 h1 h2 : UInt8)
    (rest : List UInt8) :
    canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8x ++ [c0, c1, c2, c3] ++
      fl :: r0 :: r1 :: r2 :: w0 :: w1 :: w2 :: h0 :: h1 :: h2 :: rest) =
      if (le [w0, w1, w2] + 1) * (le [h0, h1, h2] + 1) ≤ 2 ^ 32 - 1 then
        some (le [w0, w1, w2] + 1, le [h0, h1, h2] + 1)
      else none := by
  simp [canvasSize, vp8xSize, riff, webp, vp8, vp8l, vp8x]

/-- On a complete lossless header, Fresco agrees with the reference exactly when the version is
0 (W3). -/
theorem vp8l_agrees_iff (s0 s1 s2 s3 c0 c1 c2 c3 b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8l ++ [c0, c1, c2, c3] ++
        0x2f :: b0 :: b1 :: b2 :: b3 :: rest) =
      canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8l ++ [c0, c1, c2, c3] ++
        0x2f :: b0 :: b1 :: b2 :: b3 :: rest) ↔
      le [b0, b1, b2, b3] / 2 ^ 29 = 0 := by
  rw [getSize_vp8l, canvasSize_vp8l]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by simp only [reduceCtorEq, not_false_eq_true]) (by assumption)

/-- On a complete extended header, Fresco agrees with the reference exactly when the canvas has
at most `2 ^ 32 - 1` pixels (W5). -/
theorem vp8x_agrees_iff (s0 s1 s2 s3 c0 c1 c2 c3 fl r0 r1 r2 w0 w1 w2 h0 h1 h2 : UInt8)
    (rest : List UInt8) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8x ++ [c0, c1, c2, c3] ++
        fl :: r0 :: r1 :: r2 :: w0 :: w1 :: w2 :: h0 :: h1 :: h2 :: rest) =
      canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8x ++ [c0, c1, c2, c3] ++
        fl :: r0 :: r1 :: r2 :: w0 :: w1 :: w2 :: h0 :: h1 :: h2 :: rest) ↔
      (le [w0, w1, w2] + 1) * (le [h0, h1, h2] + 1) ≤ 2 ^ 32 - 1 := by
  rw [getSize_vp8x, canvasSize_vp8x]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by simp only [reduceCtorEq, not_false_eq_true]) (by assumption)

/-! ## Rejected headers

Where a complete header fails a check both functions make, both return `none`. -/

/-- The first four octets are not `'RIFF'`. -/
theorem not_riff (file : List UInt8) (hlen : 4 ≤ file.length) (h : file.take 4 ≠ riff) :
    getSize file = none ∧ canvasSize file = none := by
  have hl : (file.take 4).length = 4 := by simp [List.length_take]; omega
  constructor
  · simp only [getSize, readBuffer, List.drop_zero, List.length_cons, List.length_nil]
    rw [hl]
    simp [h]
  · simp [canvasSize, h]

/-- Octets 8 to 11 are not `'WEBP'`. -/
theorem not_webp (s0 s1 s2 s3 : UInt8) (rest : List UInt8) (hlen : 4 ≤ rest.length)
    (h : rest.take 4 ≠ webp) :
    getSize (riff ++ [s0, s1, s2, s3] ++ rest) = none ∧
      canvasSize (riff ++ [s0, s1, s2, s3] ++ rest) = none := by
  have hl : (rest.take 4).length = 4 := by simp [List.length_take]; omega
  constructor
  · simp [getSize, readBuffer, skipInt, nextByte, riff, hl]
    exact fun hw => absurd hw h
  · simp [canvasSize, riff, h]

/-- The first chunk is not `'VP8 '`, `'VP8L'` or `'VP8X'`. -/
theorem other_chunk (s0 s1 s2 s3 c0 c1 c2 c3 : UInt8) (rest : List UInt8)
    (h : [c0, c1, c2, c3] ≠ vp8 ∧ [c0, c1, c2, c3] ≠ vp8l ∧ [c0, c1, c2, c3] ≠ vp8x) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ [c0, c1, c2, c3] ++ rest) = none ∧
      canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ [c0, c1, c2, c3] ++ rest) = none := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · simp [getSize, readBuffer, skipInt, nextByte, riff, webp, h1, h2, h3]
  · simp [canvasSize, riff, webp, h1, h2, h3]

/-- A lossy header without the start code `9d 01 2a`. -/
theorem vp8_bad_start_code (s0 s1 s2 s3 c0 c1 c2 c3 t0 t1 t2 a0 a1 a2 w0 w1 h0 h1 : UInt8)
    (rest : List UInt8) (h : ¬ (a0 = 0x9d ∧ a1 = 0x01 ∧ a2 = 0x2a)) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8 ++ [c0, c1, c2, c3] ++
        t0 :: t1 :: t2 :: a0 :: a1 :: a2 :: w0 :: w1 :: h0 :: h1 :: rest) = none ∧
      canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8 ++ [c0, c1, c2, c3] ++
        t0 :: t1 :: t2 :: a0 :: a1 :: a2 :: w0 :: w1 :: h0 :: h1 :: rest) = none := by
  constructor
  · simp [getSize, readBuffer, skipInt, nextByte, skip, vp8Dimension, riff, webp, vp8]
    intro e0 e1 e2
    exact h ⟨UInt8.toNat_inj.mp e0, UInt8.toNat_inj.mp e1, UInt8.toNat_inj.mp e2⟩
  · simp [canvasSize, vp8Size, riff, webp, vp8]
    intro _ _ e0 e1 e2
    exact absurd ⟨e0, e1, e2⟩ h

/-- A lossless header without the signature `0x2f`. -/
theorem vp8l_bad_signature (s0 s1 s2 s3 c0 c1 c2 c3 sig b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (h : sig ≠ 0x2f) :
    getSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8l ++ [c0, c1, c2, c3] ++
        sig :: b0 :: b1 :: b2 :: b3 :: rest) = none ∧
      canvasSize (riff ++ [s0, s1, s2, s3] ++ webp ++ vp8l ++ [c0, c1, c2, c3] ++
        sig :: b0 :: b1 :: b2 :: b3 :: rest) = none := by
  constructor
  · simp [getSize, readBuffer, skipInt, nextByte, vp8lDimension, riff, webp, vp8, vp8l]
    intro e
    exact h (UInt8.toNat_inj.mp e)
  · simp [canvasSize, vp8lSize, riff, webp, vp8, vp8l, h]

end OracleReuse.WebP.Fresco
