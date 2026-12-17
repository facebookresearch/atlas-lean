/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.PowerUtilityBargaining
import Mathlib.Tactic

/-! Tests of the allocation formula on the whole bargaining triangle. -/

open MathlibExt.GameTheory.PowerUtilityBargaining

namespace MathlibExtTest.GameTheory.PowerUtilityBargaining

-- A genuinely concave exponent away from the square-root specialization.
example (p : ℝ × ℝ) : (p ∈ feasibleSplits ∧
    IsMaxOn (fun q : ℝ × ℝ => q.1 * q.2 ^ (2 / 5 : ℝ)) feasibleSplits p) ↔
      p = (5 / 7, 2 / 7) := by
  rw [isMaxOn_powerProduct_iff (by norm_num)]
  norm_num

-- A linear second utility gives equal shares with no strict premium.
example (p : ℝ × ℝ) : (p ∈ feasibleSplits ∧
    IsMaxOn (fun q : ℝ × ℝ => q.1 * q.2) feasibleSplits p) ↔ p = (1 / 2, 1 / 2) := by
  simpa only [Real.rpow_one, one_add_one_eq_two] using isMaxOn_powerProduct_iff (a := 1)
    (by norm_num) p

-- Both shares are positive here, yet the unspent budget prevents optimality.
example : (1 / 4, 1 / 4) ∈ feasibleSplits ∧
    ¬ IsMaxOn (fun q : ℝ × ℝ => q.1 * q.2 ^ (2 / 5 : ℝ)) feasibleSplits (1 / 4, 1 / 4) := by
  have hm : (1 / 4, 1 / 4) ∈ feasibleSplits := by norm_num [feasibleSplits]
  refine ⟨hm, fun h => ?_⟩
  have hsum := (shares_of_maximizer (by norm_num) (by norm_num) hm h).1
  norm_num at hsum

-- Spending the budget alone is not enough: a zero allocation cannot be optimal.
example {a : ℝ} (ha : 0 < a) :
    ¬ IsMaxOn (fun q : ℝ × ℝ => q.1 * q.2 ^ a) feasibleSplits (0, 1) := by
  intro h
  have hm : (0, 1) ∈ feasibleSplits := by norm_num [feasibleSplits]
  have he := (isMaxOn_powerProduct_iff ha _).1 ⟨hm, h⟩
  have hx : (0 : ℝ) = 1 / (1 + a) := congrArg Prod.fst he
  exact (one_div_pos.mpr (by linarith : 0 < 1 + a)).ne hx

#print axioms MathlibExt.GameTheory.PowerUtilityBargaining.isMaxOn_powerProduct_iff
#print axioms MathlibExt.GameTheory.PowerUtilityBargaining.isMaxOn_sqrtProduct_iff

end MathlibExtTest.GameTheory.PowerUtilityBargaining
