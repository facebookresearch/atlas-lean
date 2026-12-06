/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiRhoCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-! Client checks for the certificate of `ρ`. -/

/-- `ρ` is within `10⁻⁷` of `2.7183865`. -/
example : |alaeiRho - 2.7183865| < 1 / 10 ^ 7 := by
  obtain ⟨h1, h2⟩ := alaeiRho_mem
  rw [abs_lt]
  constructor <;> linarith

/-- `ρ ≠ e`, and the gap exceeds `10⁻⁴`. -/
example : alaeiRho ≠ Real.exp 1 ∧ 1 / 10 ^ 4 < alaeiRho - Real.exp 1 := by
  obtain ⟨h1, -⟩ := alaeiRho_mem
  have he := exp_one_lt
  exact ⟨(exp_one_lt_alaeiRho).ne', by linarith⟩

/-- The certificate excludes the rounded value `2.7183` and the value `e` rounded to `2.71828`. -/
example : ¬ alaeiRho ≤ 2.7183864 ∧ alaeiRho ≠ 2.7183 ∧ alaeiRho ≠ 2.71828 := by
  obtain ⟨h1, -⟩ := alaeiRho_mem
  refine ⟨not_le.mpr h1, ?_, ?_⟩ <;> intro h <;> rw [h] at h1 <;> norm_num at h1

/-- The threshold lies less than `10⁻⁹` from the midpoint of the two rational endpoints. -/
example : |alaeiThreshold - 1.131566659| < 1 / 10 ^ 9 := by
  obtain ⟨h1, h2⟩ := alaeiThreshold_mem
  rw [abs_lt]
  constructor <;> linarith

/-- Uniqueness is restricted to prices above one: the reflected root is a different real root. -/
example : -alaeiThreshold ≠ alaeiThreshold ∧
    MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.Q (-alaeiThreshold) = 1 := by
  constructor
  · linarith [one_lt_alaeiThreshold]
  · simpa only [MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.Q, neg_sq]
      using Q_alaeiThreshold

/--
info: 'MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.alaeiRho_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alaeiRho_mem

/--
info: 'MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exp_one_lt_alaeiRho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_one_lt_alaeiRho

/--
info: 'MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.exp_one_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_one_lt
