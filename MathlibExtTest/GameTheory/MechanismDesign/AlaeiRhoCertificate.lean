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

/-- The threshold `p*` is pinned to `2 · 10⁻⁹`. -/
example : alaeiThreshold - 1131566658 / 10 ^ 9 < 2 / 10 ^ 9 := by
  obtain ⟨h1, h2⟩ := alaeiThreshold_mem
  linarith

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
