/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoComplexityBinaryExclusions
import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddOneIff
import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow
import MathlibExt.NumberTheory.TwoComplexityLowerBound
import MathlibExt.NumberTheory.TwoComplexityMax
import Mathlib.Tactic.Linarith

/-! # Tests for binary exclusions and powers of six -/

namespace MathlibExtTest.NumberTheory.TwoComplexityBinaryExclusions

open MathlibExt.NumberTheory.TwoComplexityWanted

-- The five bits exclude both exceptional forms. The earlier bound and the expression
-- `2 + (2 + 2 * 2) * (2 + 2 * (2 * 2))` give matching integer costs.
example : complexityL 2 62 = 8 := by
  have hbits : (62 : ℕ).bitIndices = [1, 2, 3, 4, 5] := by decide
  obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length (m := 5)
    (n := 62) (by rw [hbits]; decide)
  have hlower := logb_two_add_two_le 5 62 (by decide) (by decide) (by decide) (by decide) hpow hform
  have hlog : (5 : ℝ) < Real.logb 2 ((62 : ℕ) : ℝ) := calc
    (5 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 5) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    _ < _ := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hseven : 7 < complexityL 2 62 := by
    exact_mod_cast (show (7 : ℝ) < (complexityL 2 62 : ℝ) by linarith only [hlog, hlower])
  have two : CanBuild 2 1 2 := CanBuild.base
  have six : CanBuild 2 3 6 := two.add (two.mul two)
  have ten : CanBuild 2 4 10 := two.add (two.mul (two.mul two))
  exact le_antisymm (complexityL_min_le (two.add (six.mul ten))) hseven

-- The other side of the bound is below 8 since `62 < 2^6`.
example : Real.logb 2 62 + 2 < 8 := by
  have h : Real.logb 2 62 < (6 : ℝ) := calc
    Real.logb 2 62 < Real.logb 2 ((2 : ℝ) ^ 6) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    _ = 6 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
  linarith only [h]

-- Client example using the actual sum of five distinct powers, not a bit-count hypothesis.
example : Real.logb 2 62 + 2 ≤ (complexityL 2 62 : ℝ) := by
  apply logb_two_add_two_le_of_five_powers 62 {1, 2, 3, 4, 5}
  · decide
  · decide
  · decide
  · decide

-- The second power of six is independently a sum of two powers of two.
example : complexityL 2 36 = 6 :=
  complexityL_pow_add_pow 2 5 2 (by decide) (by decide) (by decide)

-- The first exponent past the two-power cases has four set bits, not five.
example : (216 : ℕ).bitIndices = [3, 4, 6, 7] := by decide

-- At the upper endpoint, the displayed five powers and an explicit product give matching costs.
example : complexityL 2 279936 = 21 := by
  have hlower := logb_two_add_two_le_of_five_powers 279936 {7, 8, 10, 14, 18}
    (by decide) (by decide) (by decide) (by decide)
  have hlog : ((18 : ℕ) : ℝ) < Real.logb 2 (279936 : ℕ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), Real.rpow_natCast]
    norm_num
  have hcost : 20 < complexityL 2 279936 := by
    have h18 : ((18 : ℕ) : ℝ) = 18 := by norm_num
    rw [h18] at hlog
    exact_mod_cast (show (20 : ℝ) < (complexityL 2 279936 : ℝ) by linarith only [hlog, hlower])
  have six : CanBuild 2 3 6 := CanBuild.base.add (CanBuild.base.mul CanBuild.base)
  have square := six.mul six
  have cube := square.mul six
  have fourth := square.mul square
  exact le_antisymm (complexityL_min_le (cube.mul fourth)) hcost

-- Clients exercise the two-power case, the four-bit case, and the upper endpoint after a shift.
example : complexityL 2 6 = 3 := complexityL_two_pow_mul_six_pow_eq 0 1 (by decide) (by decide)

example : complexityL 2 432 = 10 := complexityL_two_pow_mul_six_pow_eq 1 3 (by decide) (by decide)

example : complexityL 2 559872 = 22 :=
  complexityL_two_pow_mul_six_pow_eq 1 7 (by decide) (by decide)

-- At 6^8, the size bound rules out costs below 21, and the exact-cost classifications
-- rule out both 21 and 22. Three squarings give a concrete 24-copy build.
example : 23 ≤ complexityL 2 1679616 ∧ complexityL 2 1679616 ≤ 24 := by
  have six : CanBuild 2 3 6 := CanBuild.base.add (CanBuild.base.mul CanBuild.base)
  have square := six.mul six
  have fourth := square.mul square
  have build : CanBuild 2 24 1679616 := fourth.mul fourth
  refine ⟨?_, complexityL_min_le build⟩
  have best := complexityL_spec ⟨24, build⟩
  have hsize := (canBuild_max 2 _ (by decide) best.one_le).2 _ best
  have h21 : 21 ≤ complexityL 2 1679616 := by
    by_contra! hc
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show complexityL 2 1679616 ≤ 20 by omega)
    exact (by decide : ¬ (1679616 : ℕ) ≤ 2 ^ 20) (hsize.trans hp)
  obtain ⟨hpow, hform⟩ := not_twoComplexity_forms_of_four_lt_bitIndices_length
    (m := 20) (n := 1679616) (by decide)
  have hne21 : complexityL 2 1679616 ≠ 21 := by
    intro hc
    obtain ⟨t, _, ht, heq⟩ := (complexityL_eq_add_one_iff 20 1679616
      (by decide) (by decide) (by decide) (by decide)).mp hc
    exact hpow ⟨t, 20, ht, heq.trans (add_comm _ _)⟩
  have hne22 : complexityL 2 1679616 ≠ 22 := by
    intro hc
    exact hform ((complexityL_eq_add_two_iff 20 1679616
      (by decide) (by decide) (by decide) (by decide)).mp hc)
  omega

example : 23 ≤ complexityL 2 1679616 ∧ complexityL 2 1679616 ≤ 24 :=
  complexityL_two_pow_mul_six_pow_bounds 0 8 (by decide) (by decide)

example : 29 ≤ complexityL 2 80621568 ∧ complexityL 2 80621568 ≤ 30 :=
  complexityL_two_pow_mul_six_pow_bounds 3 9 (by decide) (by decide)

end MathlibExtTest.NumberTheory.TwoComplexityBinaryExclusions
