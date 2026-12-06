/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for subtracting from the pricing potential at one price

At the price `2` with CDF value `1/2` the potential is `log 3`. Subtracting `log (3/2)` gives the
value `2/3`, `log 3` the value `1`, and `0` the value `1/2` itself. Outside the assumptions of the
range result it can fail: `∆ = log 6 > log 3` gives `4/3 > 1`, `∆ = -log 2` gives `2/7 < 1/2`, and
at the price `1/2` with CDF value `1` (potential `0`), `∆ = log 4` gives the negative value `-2`.
The prices `1` and `1/2`, outside the domain `p > 1` of `pricingPotential_sub_iff`, are
covered. -/

open Real
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

namespace MathlibExtTest.GameTheory.MechanismDesign.JQPotentialDiminish

/-- The closed form of DIMINISH at one price. -/
noncomputable abbrev dim (D p F : ℝ) : ℝ :=
  p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)))

theorem exp_neg_log {x : ℝ} (hx : 0 < x) : Real.exp (-Real.log x) = x⁻¹ := by
  rw [Real.exp_neg, Real.exp_log hx]

theorem pot_two_half : pricingPotential (fun _ => (1 : ℝ) / 2) 2 = Real.log 3 := by
  norm_num [pricingPotential]

theorem log_three_halves_le : Real.log (3 / 2) ≤ Real.log 3 :=
  Real.log_le_log (by norm_num) (by norm_num)

/-! ### The price `2` and the value `1/2` -/

example : dim (Real.log (3 / 2)) 2 (1 / 2) = 2 / 3 := by
  rw [dim, exp_neg_log (by norm_num)]; norm_num

example : pricingPotential (fun _ => dim (Real.log (3 / 2)) 2 (1 / 2)) 2 =
    Real.log 3 - Real.log (3 / 2) := by
  rw [← pot_two_half]
  exact pricingPotential_sub_of_le (F := fun _ => (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (by norm_num) (by rw [pot_two_half]; exact log_three_halves_le) rfl

example : (1 : ℝ) / 2 ≤ dim (Real.log (3 / 2)) 2 (1 / 2) ∧
    dim (Real.log (3 / 2)) 2 (1 / 2) ≤ 1 :=
  mem_Icc_of_le_pricingPotential (F := fun _ => (1 : ℝ) / 2)
    (F' := fun _ => dim (Real.log (3 / 2)) 2 (1 / 2)) (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num)) (by rw [pot_two_half]; exact log_three_halves_le) rfl

-- Removing the whole potential `log 3` gives `1`, and potential `0`.
example : dim (Real.log 3) 2 (1 / 2) = 1 := by
  rw [dim, exp_neg_log (by norm_num)]; norm_num

example : pricingPotential (fun _ => dim (Real.log 3) 2 (1 / 2)) 2 = 0 := by
  have h := pricingPotential_sub_of_le (F := fun _ => (1 : ℝ) / 2)
    (F' := fun _ => dim (Real.log 3) 2 (1 / 2)) (p := 2) (D := Real.log 3) (by norm_num)
    (by norm_num) (by norm_num) pot_two_half.ge rfl
  rw [h, pot_two_half, sub_self]

-- `∆ = 0` leaves the value unchanged.
example : dim 0 2 (1 / 2) = 1 / 2 := by norm_num [dim]

-- `∆ = log 6` exceeds the potential `log 3` and gives `4/3`, outside the CDF range.
example : dim (Real.log 6) 2 (1 / 2) = 4 / 3 ∧ ¬ (dim (Real.log 6) 2 (1 / 2) ≤ 1) := by
  rw [dim, exp_neg_log (by norm_num)]; norm_num

example : ¬ (Real.log 6 ≤ pricingPotential (fun _ => (1 : ℝ) / 2) 2) := by
  rw [pot_two_half, not_le]; exact Real.log_lt_log (by norm_num) (by norm_num)

-- `∆ = -log 2 < 0` gives `2/7`, below the old value `1/2`.
example : dim (-Real.log 2) 2 (1 / 2) = 2 / 7 ∧ ¬ ((1 : ℝ) / 2 ≤ dim (-Real.log 2) 2 (1 / 2)) := by
  rw [dim, neg_neg, Real.exp_log (by norm_num)]; norm_num

/-! ### Prices `1` and `1/2` -/

-- At `p = 1/2` with CDF value `1` the potential is `0`, and `∆ = log 4 > 0` gives numerator `1/2`,
-- denominator `-1/4` and the negative value `-2`.
example : pricingPotential (fun _ => (1 : ℝ)) (1 / 2) = 0 ∧
    (1 / 2 : ℝ) * 1 = 1 / 2 ∧
    (1 / 2 : ℝ) * Real.exp (-Real.log 4) + (1 / 2 - 1) * 1 * (1 - Real.exp (-Real.log 4)) = -1 / 4 ∧
    dim (Real.log 4) (1 / 2) 1 = -2 := by
  refine ⟨by norm_num [pricingPotential], by norm_num, ?_, ?_⟩
  · rw [exp_neg_log (by norm_num)]; norm_num
  · rw [dim, exp_neg_log (by norm_num)]; norm_num

-- At `∆ = log 2` the same denominator is `0`.
example :
    (1 / 2 : ℝ) * Real.exp (-Real.log 2) + (1 / 2 - 1) * 1 * (1 - Real.exp (-Real.log 2)) = 0 := by
  rw [exp_neg_log (by norm_num)]; norm_num

-- At `p = 1` the potential of `1/2` is `log 2`; removing it gives `1`.
example : pricingPotential (fun _ => (1 : ℝ) / 2) 1 = Real.log 2 ∧ dim (Real.log 2) 1 (1 / 2) = 1 ∧
    pricingPotential (fun _ => dim (Real.log 2) 1 (1 / 2)) 1 = 0 := by
  have hpot : pricingPotential (fun _ => (1 : ℝ) / 2) 1 = Real.log 2 := by
    norm_num [pricingPotential]
  refine ⟨hpot, by rw [dim, exp_neg_log (by norm_num)]; norm_num, ?_⟩
  rw [pricingPotential_sub_of_le (F := fun _ => (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (by norm_num) hpot.ge rfl, hpot, sub_self]

-- At `p = 1/2` the potential of `1/2` is `log (3/2)`; removing it gives `1`.
example : pricingPotential (fun _ => (1 : ℝ) / 2) (1 / 2) = Real.log (3 / 2) ∧
    dim (Real.log (3 / 2)) (1 / 2) (1 / 2) = 1 := by
  refine ⟨by norm_num [pricingPotential], ?_⟩
  rw [dim, exp_neg_log (by norm_num)]; norm_num

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.pricingPotential_sub_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pricingPotential_sub_of_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.mem_Icc_of_le_pricingPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_Icc_of_le_pricingPotential

end MathlibExtTest.GameTheory.MechanismDesign.JQPotentialDiminish
