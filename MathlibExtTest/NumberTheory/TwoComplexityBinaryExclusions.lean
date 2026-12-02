/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoComplexityBinaryExclusions
import MathlibExt.NumberTheory.TwoComplexityLowerBound
import Mathlib.Tactic.Linarith

/-! # The 2-complexity of an even number with five set bits -/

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

end MathlibExtTest.NumberTheory.TwoComplexityBinaryExclusions
