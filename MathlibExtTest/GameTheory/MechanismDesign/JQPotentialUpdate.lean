/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQPotentialUpdate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for CDF values under a bounded or lowered potential

* **A nonempty update.** At the price `2`, lowering the potential of the CDF value `1/2` by
  `log 2` gives the value `4/5`: the potentials are `log 3` and `log (3/2)`, and the closed form
  gives `4/5`.
* **Fact (b) is attained, so it cannot be strict.** For `F(2) = 1/2` and `D = log 3`, the bound
  `2 / (2 + exp D - 1)` equals `1/2`.
* **A false stronger claim.** The update does not scale the value by `exp D`: `4/5 < 2 · (1/2)`.
* **Fact (c) at concrete prices.** With `p = γ' = 2`, `γ = 3` and `D = R 2 - R 3`.
* **No update.** With `D = 0` the closed form returns the old value.
* **The source's form of the update.** At the price `2`, `F = 1/2` and `D = log 2`, the source's
  `(1 - (1 - exp (-D)) (1 - (1 - 1/p) F))⁻¹ F` is also `4/5`.
* **Equal thresholds.** Fact (c) also holds for `γ' = γ`, where `D = 0`; the source has
  `γ' < γ`.
-/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

namespace MathlibExtTest.GameTheory.MechanismDesign.JQPotentialUpdate

/-- The potential of the constant value `1/2` at the price `2` is `log 3`. -/
theorem pot_half : pricingPotential (fun _ => (1 / 2 : ℝ)) 2 = Real.log 3 := by
  rw [pricingPotential_eq_log]; norm_num

/-- The potential of the constant value `4/5` at the price `2` is `log (3/2)`. -/
theorem pot_four_fifths : pricingPotential (fun _ => (4 / 5 : ℝ)) 2 = Real.log (3 / 2) := by
  rw [pricingPotential_eq_log]; norm_num

/-- **A nonempty update.** Lowering by `log 2` maps `1/2` to `4/5`, both as an equation of
potentials and through the closed form. -/
example : pricingPotential (fun _ => (4 / 5 : ℝ)) 2 =
      pricingPotential (fun _ => (1 / 2 : ℝ)) 2 - Real.log 2 ∧
    (4 / 5 : ℝ) = 2 * (1 / 2) / (2 * Real.exp (-Real.log 2) +
      (2 - 1) * (1 / 2) * (1 - Real.exp (-Real.log 2))) := by
  have hpot : pricingPotential (fun _ => (4 / 5 : ℝ)) 2 =
      pricingPotential (fun _ => (1 / 2 : ℝ)) 2 - Real.log 2 := by
    rw [pot_half, pot_four_fifths, ← Real.log_div (by norm_num) (by norm_num)]
  refine ⟨hpot, ?_⟩
  exact (pricingPotential_sub_iff (F := fun _ => (1 / 2 : ℝ)) (F' := fun _ => (4 / 5 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num))).mp hpot

/-- The exponential `exp (-log 2) = 1/2` used above. -/
example : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- **Fact (b) with equality.** At `F(2) = 1/2` and `D = log 3` the bound is `1/2`. -/
example : (2 : ℝ) / (2 + Real.exp (Real.log 3) - 1) ≤ 1 / 2 ∧
    (2 : ℝ) / (2 + Real.exp (Real.log 3) - 1) = 1 / 2 := by
  refine ⟨le_cdf_of_pricingPotential_le (F := fun _ => (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) pot_half.le, ?_⟩
  rw [Real.exp_log (by norm_num)]; norm_num

/-- So the strict version of fact (b) is false. -/
example : ¬ ((2 : ℝ) / (2 + Real.exp (Real.log 3) - 1) < 1 / 2) := by
  rw [Real.exp_log (by norm_num)]; norm_num

/-- **False stronger claim.** Lowering the potential by `D` does not multiply the value by
`exp D`: here `exp (log 2) · (1/2) = 1 > 4/5`. -/
example : ¬ (Real.exp (Real.log 2) * (1 / 2 : ℝ) ≤ 4 / 5) := by
  rw [Real.exp_log (by norm_num)]; norm_num

/-- **Fact (c) at `p = γ' = 2`, `γ = 3`.** -/
example : Real.exp (Q 2 - Q 3) * (1 / 2) ≤ 2 * (1 / 2) / (2 * Real.exp (-(R 2 - R 3)) +
    (2 - 1) * (1 / 2) * (1 - Real.exp (-(R 2 - R 3)))) :=
  exp_Q_sub_mul_le_of_diminish (by norm_num) le_rfl (by norm_num) (by ring) (by norm_num)
    (by norm_num) rfl

/-- **No update.** With `D = 0` the closed form returns the old value. -/
example (p F : ℝ) (hp : 1 < p) (hF : 0 < F) :
    p * F / (p * Real.exp (-0) + (p - 1) * F * (1 - Real.exp (-0))) = F := by
  simp only [neg_zero, Real.exp_zero, mul_one, sub_self, mul_zero, add_zero]
  field_simp

/-- **The source's form of the update.** The closed form of the diminished value in the proof of
Lemma 38, `(1 - (1 - exp (-D)) (1 - (1 - 1/p) F))⁻¹ F`, gives `4/5` at `p = 2`, `F = 1/2`,
`D = log 2`, the same as the form used here. -/
example : (1 - (1 - Real.exp (-Real.log 2)) * (1 - (1 - 1 / 2) * (1 / 2 : ℝ)))⁻¹ * (1 / 2) =
    4 / 5 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- **Equal thresholds.** Fact (c) with `γ' = γ = 2`, so `D = 0`. -/
example : Real.exp (Q 2 - Q 2) * (1 / 2) ≤ 2 * (1 / 2) / (2 * Real.exp (-0) +
    (2 - 1) * (1 / 2) * (1 - Real.exp (-0))) :=
  exp_Q_sub_mul_le_of_diminish (by norm_num) le_rfl le_rfl (by ring) (by norm_num)
    (by norm_num) rfl

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.le_cdf_of_pricingPotential_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_cdf_of_pricingPotential_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.pricingPotential_sub_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pricingPotential_sub_iff

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.exp_Q_sub_mul_le_of_pricingPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_Q_sub_mul_le_of_pricingPotential

end MathlibExtTest.GameTheory.MechanismDesign.JQPotentialUpdate
