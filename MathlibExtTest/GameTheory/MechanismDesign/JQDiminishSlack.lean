/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiminishSlack
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetBounds
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for inequality (8), the slack after one DIMINISH step

A concrete step with every hypothesis witnessed: `v* = p = 2`, `γ = γ* = 3`, `δ* = 1/20`,
`κ* = 1`, `∆* = (2 - 1) / (3 · 3²) · 1 · 1/20 = 1/540`, `∆ = 1/1000`, `F(2) = 49/50`, and
`γ̄ = R⁻¹(R(3) + ∆) ∈ (1, 3)`. The slack hypothesis `R(3) + Ψ(2, F) ≤ R(2) - 1/20` follows from
`R(3) ≤ 3/8`, `R(2) ≥ 1/2` and `Ψ(2, F) = log (51/49) ≤ 2/49`; the conclusion is
`1/60 ≤ slack`.

Control: replacing the DIMINISH value by `1` makes the bound false at the same step, because
`0 < Q(γ̄) - Q(3) ≤ ∆ / γ̄ < 1/1000` makes the third term at least `999/50`. Boundary: at `γ̄ = γ`
the denominator `e^{Q(γ) - Q(γ)} - 1` is `0` and Lean's division makes the third term `0`; the
source excludes this case. -/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (alaeiV_le)

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiminishSlack

/-- The new threshold `γ̄ = R⁻¹(R(3) + 1/1000)`. -/
noncomputable abbrev γb : ℝ := Rinv (R 3 + 1 / 1000)

theorem R_three_pos : 0 < R 3 := R_pos (by norm_num)

theorem R_γb : R γb = R 3 + 1 / 1000 := R_Rinv (by linarith [R_three_pos])

theorem one_lt_γb : 1 < γb := one_lt_Rinv (by linarith [R_three_pos])

theorem γb_lt_three : γb < 3 := by
  have h := Rinv_lt_Rinv R_three_pos (show R 3 < R 3 + 1 / 1000 by linarith)
  rwa [Rinv_R (by norm_num)] at h

/-- The single-buyer slack at `p = 2`: `R(3) + Ψ(2, 49/50) ≤ R(2) - 1/20`. -/
theorem slack_two : R 3 + pricingPotential (fun _ => (49 : ℝ) / 50) 2 ≤ R 2 - 1 / 20 := by
  have h3 := alaeiV_le (show (1 : ℝ) < 3 by norm_num)
  have h2 := inv_le_R (show (1 : ℝ) < 2 by norm_num)
  have hpot : pricingPotential (fun _ => (49 : ℝ) / 50) 2 = Real.log (51 / 49) := by
    norm_num [pricingPotential]
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 51 / 49 by norm_num)
  rw [hpot]
  norm_num at h3 h2 hlog ⊢
  linarith

/-- **Inequality (8) at the concrete step:** `1/60 ≤ slack`. -/
theorem slack_ge : (3 : ℝ) ^ 2 * (1 / 540) / 1 ≤
    3 - (49 / 50 + 2 * (1 - 49 / 50)) - (2 - 1) *
      (2 * (49 / 50) / (2 * Real.exp (-(1 / 1000)) + (2 - 1) * (49 / 50) *
        (1 - Real.exp (-(1 / 1000)))) - 49 / 50) / (Real.exp (Q γb - Q 3) - 1) :=
  le_slack_of_diminish (F := fun _ => (49 : ℝ) / 50)
    (F' := fun _ => 2 * (49 / 50) / (2 * Real.exp (-(1 / 1000)) + (2 - 1) * (49 / 50) *
      (1 - Real.exp (-(1 / 1000)))))
    (p := 2) (vs := 2) (γs := 3) (γ := 3) (δs := 1 / 20) (κ := 1) (Ds := 1 / 540)
    (D := 1 / 1000) (by norm_num) le_rfl (by norm_num) one_lt_γb γb_lt_three le_rfl R_γb
    (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl (by norm_num) (by norm_num)
    (by norm_num) rfl slack_two

/-- The left side of (8) at the concrete step is `1/60 > 0`. -/
example : (0 : ℝ) < (3 : ℝ) ^ 2 * (1 / 540) / 1 := by norm_num

/-- `0 < Q(γ̄) - Q(3) < 1/1000` at the concrete step. -/
theorem Q_drop_mem : 0 < Q γb - Q 3 ∧ Q γb - Q 3 < 1 / 1000 := by
  have hx0 : 0 < Q γb - Q 3 :=
    sub_pos.2 (strictAntiOn_Q one_lt_γb (show (1 : ℝ) < 3 by norm_num) γb_lt_three)
  have h := (Q_sub_le_R_sub_le one_lt_γb γb_lt_three.le).1
  rw [R_γb, add_sub_cancel_left] at h
  exact ⟨hx0, by nlinarith [one_lt_γb]⟩

/-- **Control: the DIMINISH value is needed.** With the new value `1` in place of the closed form
the bound fails at the same step: the third term is at least `(1/50) / (1/999) = 999/50`. -/
example : ¬ ((3 : ℝ) ^ 2 * (1 / 540) / 1 ≤
    3 - (49 / 50 + 2 * (1 - 49 / 50)) - (2 - 1) * (1 - 49 / 50) /
      (Real.exp (Q γb - Q 3) - 1)) := by
  obtain ⟨hx0, hx1⟩ := Q_drop_mem
  have he := Real.exp_bound_div_one_sub_of_interval hx0.le (by linarith)
  have hinv : 1 / (1 - (Q γb - Q 3)) ≤ 1 / (999 / 1000) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hE0 : 0 < Real.exp (Q γb - Q 3) - 1 := by linarith [Real.add_one_lt_exp hx0.ne']
  have hE1 : Real.exp (Q γb - Q 3) - 1 ≤ 1 / 999 := by
    have := he.trans hinv
    norm_num at this ⊢
    linarith
  have hterm : (1 / 50 : ℝ) / (1 / 999) ≤ (1 / 50) / (Real.exp (Q γb - Q 3) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hE0 hE1
  rw [not_le]
  norm_num at hterm ⊢
  linarith

/-- **Boundary `γ̄ = γ`.** The denominator is `0` and the third term is `0` by Lean's division;
the source assumes `∆ > 0`, so `γ̄ < γ`. -/
example (p F F' γ : ℝ) : (p - 1) * (F' - F) / (Real.exp (Q γ - Q γ) - 1) = 0 := by simp

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.le_slack_of_diminish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_slack_of_diminish

end MathlibExtTest.GameTheory.MechanismDesign.JQDiminishSlack
