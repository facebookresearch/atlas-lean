/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetBounds
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the lower size and drop bounds of the potential budget `R`

The drop bound at the two prices `2` and `3`, with equal endpoints, and the bounds on the inverse
budget that (29) of Jin, Lu, Qi, Tang and Xiao states for `0 < ε < 1`, here for every `c > 0`,
from `inv_le_R` and the landed `alaeiV_le`. Controls: the drop of `R` from `2` to `3` exceeds
`(3 - 2) / 3²`, so the bound cannot be reversed. Dividing by the smaller endpoint squared instead
of the larger one fails at `10` and `20`. The drop bound fails at `a = 1 < b = 2`, and the lower
size bound fails at the price `1` and at `1/2`. -/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (alaeiV_le)

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingBudgetBounds

/-! ### The drop bound -/

/-- The drop of `R` from the price `2` to the price `3` is at least `(3 - 2) / 3² = 1/9`. -/
theorem drop_two_three : (1 : ℝ) / 9 ≤ R 2 - R 3 := by
  have h := sub_div_sq_le_R_sub (a := 2) (b := 3) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Equal endpoints: both sides of the drop bound are `0`. -/
example : ((2 : ℝ) - 2) / 2 ^ 2 = 0 ∧ R 2 - R 2 = 0 ∧ ((2 : ℝ) - 2) / 2 ^ 2 ≤ R 2 - R 2 :=
  ⟨by norm_num, sub_self _, sub_div_sq_le_R_sub (by norm_num) le_rfl⟩

/-- `R 3 ≤ 3 / 8`, from `alaeiV_le`. -/
theorem R_three_le : R 3 ≤ 3 / 8 := by
  have h := alaeiV_le (show (1 : ℝ) < 3 by norm_num)
  norm_num at h ⊢
  linarith

/-- The drop bound cannot be reversed: `R 2 - R 3 ≥ 1/2 - 3/8 = 1/8 > 1/9`. -/
example : ¬ (R 2 - R 3 ≤ ((3 : ℝ) - 2) / 3 ^ 2) := by
  have h2 := inv_le_R (show (1 : ℝ) < 2 by norm_num)
  have h3 := R_three_le
  norm_num at h2 ⊢
  linarith

/-- `R 10 ≤ 10 / 99`, from `alaeiV_le`. -/
theorem R_ten_le : R 10 ≤ 10 / 99 := by
  have h := alaeiV_le (show (1 : ℝ) < 10 by norm_num)
  norm_num at h ⊢
  linarith

/-- The smaller endpoint squared is too small a divisor: `(20 - 10) / 10² = 1/10` exceeds
`R 10 - R 20 ≤ 10/99 - 1/20`. -/
example : ¬ (((20 : ℝ) - 10) / 10 ^ 2 ≤ R 10 - R 20) := by
  have h10 := R_ten_le
  have h20 := inv_le_R (show (1 : ℝ) < 20 by norm_num)
  norm_num at h20 ⊢
  linarith

/-- At `a = 1 < b = 2` the drop bound fails: `R 1 = 0` by `log 0 = 0`, and `R 2 > 0`. -/
example : ¬ (((2 : ℝ) - 1) / 2 ^ 2 ≤ R 1 - R 2) := by
  have h1 : R 1 = 0 := by norm_num [R]
  have h2 := R_pos (show (1 : ℝ) < 2 by norm_num)
  rw [h1]
  norm_num
  linarith

/-! ### The lower size bound and the inverse budget -/

example : (1 : ℝ) / 2 ≤ R 2 := inv_le_R (by norm_num)

/-- For every `c > 0`, `1 / c ≤ Rinv c ≤ 1 / c + 1`. At `c = ε` with `0 < ε < 1`, these are the
first two inequalities of (29) in Jin, Lu, Qi, Tang and Xiao, Appendix E.1. -/
theorem inv_le_Rinv_le {c : ℝ} (hc : 0 < c) : 1 / c ≤ Rinv c ∧ Rinv c ≤ 1 / c + 1 := by
  have hu := one_lt_Rinv hc
  have h1 := inv_le_R hu
  have h2 := alaeiV_le hu
  rw [R_Rinv hc] at h1 h2
  have hu0 : 0 < Rinv c := by linarith
  have hu2 : 0 < Rinv c ^ 2 - 1 := by nlinarith
  rw [div_le_iff₀ hu0] at h1
  rw [le_div_iff₀ hu2] at h2
  constructor
  · rw [div_le_iff₀ hc]; linarith
  · have : Rinv c - 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; nlinarith
    linarith

example : 2 ≤ Rinv (1 / 2) ∧ Rinv (1 / 2) ≤ 3 := by
  have h := inv_le_Rinv_le (show (0 : ℝ) < 1 / 2 by norm_num)
  norm_num at h
  exact h

/-- At the excluded price `p = 1` the lower bound fails: `R 1 = 0 < 1`. -/
example : ¬ ((1 : ℝ) / 1 ≤ R 1) := by
  norm_num [R]

/-- Below `1` the lower bound fails: `R (1/2) = -(log 3) / 2 < 0 < 2`. -/
example : ¬ ((1 : ℝ) / (1 / 2) ≤ R (1 / 2)) := by
  have hR : R (1 / 2) = -(Real.log 3 / 2) := by
    rw [R, show ((1 : ℝ) / 2) ^ 2 / ((1 / 2) ^ 2 - 1) = -(1 / 3) by norm_num, Real.log_neg_eq_log,
      Real.log_div one_ne_zero (by norm_num), Real.log_one]
    ring
  have h3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  rw [hR]
  norm_num
  linarith

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.sub_div_sq_le_R_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_div_sq_le_R_sub

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.inv_le_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_le_R

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingBudgetBounds
