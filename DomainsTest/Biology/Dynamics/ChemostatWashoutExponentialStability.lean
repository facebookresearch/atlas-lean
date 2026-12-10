/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemostatWashoutExponentialStability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Tests for the unconditional exponential stability of chemostat washout

With `μm = 4`, `Ks = 1`, `Sf = 1`, `y = 2` and `D = 3`, the critical rate is `Dc = 2 < D`.
Every solution on `[0, ∞)` from the closed quadrant near washout converges to washout, and the
existence clause, at a state off washout, forces the constant `C` to be at least `1`.
-/

open Filter Set Topology
open Domains.Biology.Dynamics.Chemostat
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

namespace DomainsTest.Biology.Dynamics.ChemostatWashoutExponentialStability

-- Every solution on `[0, ∞)` from the quadrant within `δ` of washout converges to washout.
example : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin 2 → ℝ, 0 ≤ x 0 → ‖x 0 - ![0, 1]‖ < δ →
    IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate 4 1) 3 1 2) (Ici 0) →
      Tendsto x atTop (𝓝 ![0, 1]) := by
  obtain ⟨δ, C, α, hδ, -, hα, h⟩ := washout_exponentially_stable (μm := 4) (Ks := 1) (D := 3)
    (Sf := 1) (y := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [mmRate])
  refine ⟨δ, hδ, fun x h₀ hx₀ hx ↦ ?_⟩
  have hb := (h (x 0) h₀ hx₀).2 x rfl hx
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-(α * t)) * ‖x 0 - ![0, 1]‖) atTop (𝓝 0) := by
    have h := (hexp.const_mul C).mul_const ‖x 0 - ![0, 1]‖
    rwa [mul_zero, zero_mul] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht using hb t ht

-- The existence clause at the quadrant state `(0, 1 + δ / 2)`, off washout, and the bound at
-- `t = 0` give `C ≥ 1`.
example : ∃ δ C α : ℝ, 0 < δ ∧ 1 ≤ C ∧ 0 < α := by
  obtain ⟨δ, C, α, hδ, -, hα, h⟩ := washout_exponentially_stable (μm := 4) (Ks := 1) (D := 3)
    (Sf := 1) (y := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [mmRate])
  refine ⟨δ, C, α, hδ, ?_, hα⟩
  let x₀ : Fin 2 → ℝ := ![0, 1 + δ / 2]
  have h₀ : 0 ≤ x₀ := by
    intro i
    fin_cases i
    · simp [x₀]
    · simp [x₀]
      linarith
  have hv1 : (x₀ - ![0, 1] : Fin 2 → ℝ) 1 = δ / 2 := by simp [x₀]
  have hlt : ‖x₀ - ![0, 1]‖ < δ := by
    refine (pi_norm_lt_iff hδ).2 fun i ↦ ?_
    fin_cases i
    · simpa [x₀] using hδ
    · change ‖(x₀ - ![0, 1] : Fin 2 → ℝ) 1‖ < δ
      rw [hv1, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  have hpos : 0 < ‖x₀ - ![0, 1]‖ :=
    lt_of_lt_of_le (by rw [hv1, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
      (norm_le_pi_norm (x₀ - ![0, 1]) 1)
  obtain ⟨⟨x, hx0, hx⟩, hbound⟩ := h x₀ h₀ hlt
  have hb := hbound x hx0 hx 0 le_rfl
  rw [hx0, mul_zero, neg_zero, Real.exp_zero, mul_one] at hb
  by_contra hC
  have : C * ‖x₀ - ![0, 1]‖ < ‖x₀ - ![0, 1]‖ := by nlinarith [not_le.mp hC]
  linarith

end DomainsTest.Biology.Dynamics.ChemostatWashoutExponentialStability
