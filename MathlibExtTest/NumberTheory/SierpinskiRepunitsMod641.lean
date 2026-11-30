/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SierpinskiRepunitsMod641
import MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne

/-! # Tests for Sierpiński repunits modulo 641 -/

open MetaMathlibExt
open MetaMathlibExt.infinite_riesel_repunits_mod_two_pow_64_sub_one
  (repunit_eq_sum repunit_ge_length)

-- Check the geometric sum and length bound independently at the smallest base.
example : repstring 2 1 0 3 = (∑ i ∈ Finset.range 3, (2 : ℕ) ^ i) :=
  repstring_two_one_zero_three.trans (by decide : (∑ i ∈ Finset.range 3, (2 : ℕ) ^ i) = 7).symm

example : 3 ≤ repstring 2 1 0 3 := repstring_two_one_zero_three ▸ (by decide : 3 ≤ 7)

-- The same binary example using the two promoted lemmas.
example : repstring 2 1 0 3 = (∑ i ∈ Finset.range 3, (2 : ℕ) ^ i) :=
  repunit_eq_sum (by decide)

example : 3 ≤ repstring 2 1 0 3 := repunit_ge_length (by decide)

-- Check each half-period divisor and the divisor for the full-period class directly.
example : (3 : ℕ) ∣ 2 ^ 1 + 1 ∧ (5 : ℕ) ∣ 2 ^ 2 + 1 ∧ (17 : ℕ) ∣ 2 ^ 4 + 1 ∧
    (257 : ℕ) ∣ 2 ^ 8 + 1 ∧ (65537 : ℕ) ∣ 2 ^ 16 + 1 ∧ (6700417 : ℕ) ∣ 2 ^ 32 + 1 ∧
    (641 : ℕ) ∣ 2 ^ 64 - 1 := by decide

-- Compute the repunit residues from the ordinary natural-number geometric quotient.
-- In the first class the base is 1 modulo 641, so the reduced length is modulo 641;
-- in the other three classes the reduced lengths are modulo 640.
example : (((642 ^ 128) ^ 5 - 1) / 641 : ℕ) % 641 = 640 ∧
    (((147 ^ 128) ^ 3 * 147 - 1) / 146 : ℕ) % 641 = 640 ∧
    (((265 ^ 128) ^ 4 * 265 - 1) / 264 : ℕ) % 641 = 640 ∧
    (((378 ^ 128) ^ 2 * 378 - 1) / 377 : ℕ) % 641 = 640 := by decide

-- The reduced length 385 in base 147 exhibits proper divisors at three exponents:
-- modulo 3 the base is zero, modulo 5 it has order four, and modulo 641 the repunit is -1.
example :
    let k : ℕ := ((147 ^ 128) ^ 3 * 147 - 1) / 146
    3 ∣ k * 2 + 1 ∧ 3 < k * 2 + 1 ∧
    5 ∣ k * 2 ^ 2 + 1 ∧ 5 < k * 2 ^ 2 + 1 ∧
    641 ∣ k * 2 ^ 64 + 1 ∧ 641 < k * 2 ^ 64 + 1 := by decide

-- The length-three repunits in an odd and an even admissible base are both odd.
example : Odd (21757 : ℕ) ∧ Odd (412807 : ℕ) ∧
    ((147 ^ 3 - 1) / 146 : ℕ) = 21757 ∧ ((642 ^ 3 - 1) / 641 : ℕ) = 412807 := by decide

example : {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧ N = repstring 147 1 0 t ∧ IsSierpinskiNumber N}.Infinite :=
  infinite_sierpinski_repunits_mod_641 (b := 147) (by decide) ⟨147, by decide, by decide⟩ (by decide)

example : {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧ N = repstring 642 1 0 t ∧ IsSierpinskiNumber N}.Infinite :=
  infinite_sierpinski_repunits_mod_641 (b := 642) (by decide) ⟨1, by decide, by decide⟩ (by decide)
