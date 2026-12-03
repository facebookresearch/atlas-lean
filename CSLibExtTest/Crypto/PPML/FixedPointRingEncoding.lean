/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.FixedPointRingEncoding

/-!
# Examples of fixed-point numbers encoded in a modular ring

Small instances of the signed range, the fixed-point type, the encoding and its signed residue
(with a modulus that is not prime and one just below the bound), both truncations, and
SecureML's truncation next to an arithmetic right shift.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.FixedPointRingEncoding

open Cslib.Crypto.PPML.DReLUFromMSB (toSigned)

-- `ℤ⟨3⟩` has the `2 ^ 3 - 1` integers from `-3` to `3`; `ℤ⟨0⟩` is `{0}` by convention.
private theorem signedRange_three : signedRange 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide

private theorem signedRange_zero : signedRange 0 = {0} := by decide

private theorem card_signedRange :
    (signedRange 1).card = 2 ^ 1 - 1 ∧ (signedRange 2).card = 2 ^ 2 - 1 ∧
      (signedRange 5).card = 2 ^ 5 - 1 := by decide

-- `ℚ⟨3,2⟩` has largest element `3 / 4 = 2 ^ (e - 1) - 2 ^ (-f)` with `e = 1`, and not `1`.
private theorem fixedPoint_three_two : (3 / 4 : ℚ) ∈ fixedPoint 3 2 ∧ (1 : ℚ) ∉ fixedPoint 3 2 := by
  refine ⟨⟨3, by decide, by norm_num⟩, ?_⟩
  rw [(fixedPoint_samples_Icc (by norm_num) _).1]
  rintro ⟨-, -, h⟩
  norm_num at h

-- With `e = k - f = 0` (`k = f = 2`) the interval is `[-1/4, 1/4]`; with `e < 0` (`k = 1`,
-- `f = 3`) it is `[0, 0]`, and `ℚ⟨1,3⟩ = {0}`.
private theorem fixedPoint_edges :
    (1 / 4 : ℚ) ∈ fixedPoint 2 2 ∧ (-1 / 4 : ℚ) ∈ fixedPoint 2 2 ∧ (1 / 2 : ℚ) ∉ fixedPoint 2 2 ∧
      fixedPoint 1 3 = {0} := by
  refine ⟨⟨1, by decide, by norm_num⟩, ⟨-1, by decide, by norm_num⟩, ?_, ?_⟩
  · rw [(fixedPoint_samples_Icc (by norm_num) _).1]
    rintro ⟨-, -, h⟩
    norm_num at h
  · rw [fixedPoint, show signedRange 1 = {0} by decide, Finset.coe_singleton,
      Set.image_singleton]
    norm_num

-- `int_f` reads back the representation.
private theorem intF_example : intF 2 (3 / 4) = 3 := by norm_num [intF]

-- `fld` is injective on `ℤ⟨3⟩` for the modulus `9 > 2 ^ 3`, which is not prime, and the signed
-- residue inverts it there.
private theorem fld_nine :
    (∀ x ∈ signedRange 3, ∀ y ∈ signedRange 3, fld 9 x = fld 9 y → x = y) ∧
      ∀ x ∈ signedRange 3, (fld 9 x).valMinAbs = x := by decide

-- Below the bound, at `q = 6 = 2 ^ 3 - 2`, the two ends of `ℤ⟨3⟩` collide.
private theorem fld_six_collides : fld 6 3 = fld 6 (-3) ∧ (3 : ℤ) ≠ -3 := by decide

-- Every sum, difference and product of elements of `ℤ⟨3⟩` that stays in `ℤ⟨3⟩` is recovered in
-- `ZMod 11` by the signed residue.
private theorem recover_eleven :
    ∀ a ∈ signedRange 3, ∀ b ∈ signedRange 3,
      (a + b ∈ signedRange 3 → (fld 11 a + fld 11 b).valMinAbs = a + b) ∧
      (a - b ∈ signedRange 3 → (fld 11 a - fld 11 b).valMinAbs = a - b) ∧
      (a * b ∈ signedRange 3 → (fld 11 a * fld 11 b).valMinAbs = a * b) := by decide

-- The theorem applies to integers outside `ℤ⟨4⟩` whose sum is in range: `20 + (-15) = 5`.
private theorem recover_outside : (fld 17 20 + fld 17 (-15)).valMinAbs = 5 :=
  ((recover_of_mem (k := 4) (by norm_num) 20 (-15)).1 (by decide)).1

-- Addition overflows too: `7 + 7 = 14` is read back as `14 - 17 = -3`.
private theorem add_overflow : (14 : ℤ) ∉ signedRange 4 ∧ (fld 17 7 + fld 17 7).valMinAbs = -3 := by
  decide

-- Truncations by `f` bits: `-5 / 4 = -1.25` rounds down to `-2` and to nearest to `-1`; the ties
-- `5 / 2`, `-5 / 2` and `6 / 4` go down.
private theorem trunc_examples :
    truncDown 2 (-5) = -2 ∧ truncNearest 2 (-5) = -1 ∧ truncNearest 1 5 = 2 ∧
      truncNearest 1 (-5) = -3 ∧ truncNearest 2 6 = 1 ∧ truncNearest 2 7 = 2 ∧
      truncDown 0 (-9) = -9 := by
  simp only [truncDown, truncNearest, Int.floor_eq_iff, Int.ceil_eq_iff]
  norm_num

-- Rounding down discards the low bits: `(-5) >>> 2 = -2`.
private theorem truncDown_shift : truncDown 2 (-5) = (-5) >>> 2 ∧ (-5 : ℤ) >>> 2 = -2 :=
  ⟨truncDown_eq_shiftRight 2 (-5), by decide⟩

-- SecureML at width `8`: `z = -5` is stored as `251`; truncating one bit gives `254`, read as
-- `-2 = Int.tdiv (-5) 2`, while the arithmetic right shift gives `-3`.
private theorem secureML_minus_five :
    toSigned 8 (2 ^ 8 - 5) = -5 ∧ (2 ^ 8 - 5 / 2 ^ 1) % 2 ^ 8 = 254 ∧ toSigned 8 254 = -2 ∧
      (-5 : ℤ).tdiv (2 ^ 1) = -2 ∧ (-5 : ℤ) >>> 1 = -3 := by decide

-- For `|z| < 2 ^ ℓD` the truncation wraps `2 ^ ℓ` to `0`: `z = -1` truncates to `0`, the shift
-- to `-1`.
private theorem secureML_minus_one :
    (2 ^ 8 - 1 / 2 ^ 1) % 2 ^ 8 = 0 ∧ toSigned 8 0 = 0 ∧ (-1 : ℤ) >>> 1 = -1 := by decide

-- At the end of the two's-complement range, `z = -128` is stored as `128` and read back.
private theorem secureML_min : toSigned 8 (2 ^ 8 - 128) = -128 := by decide

-- The hypotheses of `secureML_trunc_neg` hold for `z = -5`, `ℓ = 8`, and the conclusion gives the
-- values above.
private theorem secureML_instance :
    toSigned 8 ((2 ^ 8 - (-5 : ℤ).natAbs / 2 ^ 1) % 2 ^ 8) = (-5 : ℤ).tdiv (2 ^ 1) :=
  (secureML_trunc_neg (ℓ := 8) (ℓD := 1) (by norm_num) (by norm_num)).2.1

end Cslib.Crypto.PPML.FixedPointRingEncoding
