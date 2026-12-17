/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstantCertificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Clients of the rational enclosure of `C*`

* The enclosure, the rounding to five places and the chain `C* < 2.6202 < e < ρ`.
* Consequences: `|C* - 2.62016| ≤ 5 · 10⁻⁶`, the coarse bound `C* < 2209 / 840`, and agreement with
  the earlier bounds `5 / 2 ≤ C* < 3`.
* Wrong claims refuted: `C*` is not `2.6202`, `2.6202 ≤ C*` is false, the rounding is neither
  `2.62015` nor `2.62017`, and `e ≤ C*` is false.
-/

open Real
open MathlibExt.GameTheory.MechanismDesign AnonymousPricingConstant

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingConstantCertificate

example : (2.620155 : ℝ) ≤ cStar ∧ cStar < 2.620165 := cStar_mem

example : round (cStar * 10 ^ 5) = 262016 := round_cStar_mul

example : cStar < 2.6202 ∧ (2.6202 : ℝ) < Real.exp 1 ∧ Real.exp 1 < ExAnteRelaxation.alaeiRho ∧
    (0.08 : ℝ) < ExAnteRelaxation.alaeiRho - cStar :=
  cStar_lt_exp_one_lt_alaeiRho

/-- Within `5 · 10⁻⁶` of `2.62016`. -/
example : |cStar - 2.62016| ≤ 5 / 10 ^ 6 := by
  obtain ⟨h1, h2⟩ := cStar_mem
  rw [abs_le]
  constructor <;> linarith

/-- The coarse rational bound `C* < 2209 / 840 < 2.63`. -/
example : cStar < 2209 / 840 ∧ (2209 / 840 : ℝ) < 2.63 := by
  obtain ⟨-, h2⟩ := cStar_mem
  exact ⟨by linarith, by norm_num⟩

/-- The enclosure lies inside the earlier bounds `5 / 2 ≤ C* < 3`. -/
example : 5 / 2 ≤ cStar ∧ cStar < 3 := ⟨five_halves_le_cStar, cStar_lt_three⟩

example : (5 / 2 : ℝ) < 2.620155 ∧ (2.620165 : ℝ) < 3 := by norm_num

/-! ### Wrong claims -/

/-- `2.6202` is an upper bound, not the value. -/
example : cStar ≠ 2.6202 ∧ ¬ (2.6202 : ℝ) ≤ cStar := by
  obtain ⟨-, h2⟩ := cStar_mem
  exact ⟨by intro h; linarith, by intro h; linarith⟩

/-- The rounding is neither `2.62015` nor `2.62017`. -/
example : round (cStar * 10 ^ 5) ≠ 262015 ∧ round (cStar * 10 ^ 5) ≠ 262017 := by
  rw [round_cStar_mul]
  decide

/-- `C*` is strictly below `e`. -/
example : ¬ Real.exp 1 ≤ cStar := by
  obtain ⟨h, h', -⟩ := cStar_lt_exp_one_lt_alaeiRho
  intro hle
  linarith

/-! ### Axiom guards -/

-- The integral alone is smaller than the constant by two.
example : (0.620155 : ℝ) ≤ (∫ x in Set.Ioi (1 : ℝ), integrand x) ∧
    (∫ x in Set.Ioi (1 : ℝ), integrand x) < 0.620165 := by
  obtain ⟨hl, hu⟩ := cStar_mem
  unfold cStar at hl hu
  constructor <;> linarith

-- The lower endpoint of the certified rounding bin is a half-integer after scaling.
example : round (262015.5 : ℝ) = 262016 := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> norm_num

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.cStar_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cStar_mem

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.round_cStar_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms round_cStar_mul

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.cStar_lt_exp_one_lt_alaeiRho' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cStar_lt_exp_one_lt_alaeiRho

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPricingConstantCertificate
