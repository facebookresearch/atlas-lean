/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQExpEstimates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the exponential comparisons of `R` and `Q`

* At `x = 2`, `y = 3`, the two sides of Lemma 28.2 bracket `1 - exp (-(Q 2 - Q 3))`, and items 3
  and 4 bracket `A = exp (R 2 - R 3) / (1 + exp (R 2 - R 3))` in `[1/3, 2/3]`.
* At `x = y` the inequalities are equalities, so none of them is strict in general.
* Item 4 cannot be strengthened by replacing `y` with `x` on the right: at `x = 2`, `y = 3`,
  `(x - 1) A > 1 - 1 / x`, because `R 2 > R 3`.
-/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

namespace MathlibExtTest.GameTheory.MechanismDesign.JQExpEstimates

/-- Lemma 28.2 at `x = 2`, `y = 3`. -/
example : 1 / 3 * (1 - Real.exp (-(R 2 - R 3))) ≤ 1 - Real.exp (-(Q 2 - Q 3)) ∧
    1 - Real.exp (-(Q 2 - Q 3)) ≤ 1 / 2 * (1 - Real.exp (-(R 2 - R 3))) :=
  ⟨one_sub_exp_neg_Q_sub_ge (by norm_num) (by norm_num),
    one_sub_exp_neg_Q_sub_le (by norm_num) (by norm_num)⟩

/-- Items 3 and 4 at `x = 2`, `y = 3` bracket `A` in `[1/3, 2/3]`. -/
theorem bracket_two_three :
    1 / 3 ≤ Real.exp (R 2 - R 3) / (2 + Real.exp (R 2 - R 3) - 1) ∧
      Real.exp (R 2 - R 3) / (2 + Real.exp (R 2 - R 3) - 1) ≤ 2 / 3 := by
  have h3 := inv_le_exp_R_sub_div (x := 2) (y := 3) (by norm_num) (by norm_num)
  have h4 := sub_one_mul_exp_R_sub_div_le (x := 2) (y := 3) (by norm_num) (by norm_num)
  norm_num at h3 h4 ⊢
  exact ⟨h3, by linarith⟩

/-- At `x = y` the bounds of Lemma 28.2 and the two sides of items 3 and 4 coincide. -/
example (x : ℝ) (hx : 1 < x) :
    1 / x * (1 - Real.exp (-(R x - R x))) = 1 - Real.exp (-(Q x - Q x)) ∧
      Real.exp (R x - R x) / (x + Real.exp (R x - R x) - 1) = 1 / x ∧
      (x - 1) * (Real.exp (R x - R x) / (x + Real.exp (R x - R x) - 1)) = 1 - 1 / x := by
  have hx0 : x ≠ 0 := by linarith
  simp only [sub_self, neg_zero, Real.exp_zero]
  have hx1 : x + 1 - 1 = x := by ring
  refine ⟨by ring, by rw [hx1, one_div], ?_⟩
  rw [hx1]
  field_simp

/-- Item 3 is not strict: at `x = y = 2` both sides are `1/2`. -/
example : ¬ (1 / 2 < Real.exp (R 2 - R 2) / (2 + Real.exp (R 2 - R 2) - 1)) := by
  simp

/-- **Refuted strengthening of item 4.** Replacing `1 - 1 / y` by `1 - 1 / x` fails at `x = 2`,
`y = 3`: `R 2 > R 3`, so `exp (R 2 - R 3) > 1` and `A > 1/2`. -/
theorem not_item4_with_x :
    ¬ ((2 - 1) * (Real.exp (R 2 - R 3) / (2 + Real.exp (R 2 - R 3) - 1)) ≤ 1 - 1 / 2) := by
  have hR : R 3 < R 2 := strictAntiOn_R (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3)
    (by norm_num)
  have hE : 1 < Real.exp (R 2 - R 3) := Real.one_lt_exp_iff.mpr (by linarith)
  have hden : 0 < 2 + Real.exp (R 2 - R 3) - 1 := by linarith
  intro h
  have h' : Real.exp (R 2 - R 3) / (2 + Real.exp (R 2 - R 3) - 1) ≤ 1 / 2 := by
    norm_num at h ⊢; linarith
  rw [div_le_iff₀ hden] at h'
  linarith

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.one_sub_exp_neg_Q_sub_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_exp_neg_Q_sub_ge

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.one_sub_exp_neg_Q_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_exp_neg_Q_sub_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.inv_le_exp_R_sub_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_le_exp_R_sub_div

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.sub_one_mul_exp_R_sub_div_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_one_mul_exp_R_sub_div_le

end MathlibExtTest.GameTheory.MechanismDesign.JQExpEstimates
