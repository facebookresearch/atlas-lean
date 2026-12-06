/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem

/-! # Tests for Carathéodory linear systems -/

open MeasureTheory Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE.Caratheodory

private noncomputable def step (t : ℝ) : ℝ := if 0 < t then 1 else 0

private def ramp (t : ℝ) : ℝ := max 0 t

private theorem integrableOn_step : IntegrableOn step (Icc (-1 : ℝ) 1) := by
  have h : step = (Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
    funext t
    simp [step, Set.indicator]
  rw [h]
  have hc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      intervalIntegrable_const
  exact Integrable.indicator hc measurableSet_Ioi

private theorem lipschitz_ramp : LipschitzWith 1 ramp := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ramp]
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · rw [max_eq_right hs, max_eq_right ht]
  · rw [max_eq_right hs, max_eq_left (le_of_not_ge ht), sub_zero, abs_of_nonneg hs]
    exact (show s ≤ s - t by linarith).trans (le_abs_self _)
  · rw [max_eq_left (le_of_not_ge hs), max_eq_right ht, zero_sub, abs_neg, abs_of_nonneg ht]
    exact (show t ≤ -(s - t) by linarith).trans (neg_le_abs _)
  · rw [max_eq_left (le_of_not_ge hs), max_eq_left (le_of_not_ge ht), sub_self, abs_zero]
    exact abs_nonneg _

private theorem ramp_deriv_of_neg {t : ℝ} (ht : t < 0) : HasDerivAt ramp 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact max_eq_left (le_of_lt (show s < 0 from hs))

private theorem ramp_deriv_of_pos {t : ℝ} (ht : 0 < t) : HasDerivAt ramp 1 t := by
  refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact max_eq_right (le_of_lt (show 0 < s from hs))

-- This witness is proved directly, without invoking the existence or integral-equation theorem.
private theorem step_solution :
    IsSolution (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ) (-1) 1 step 0 ramp := by
  refine ⟨lipschitz_ramp.lipschitzOnWith.absolutelyContinuousOnInterval, by norm_num [ramp], ?_⟩
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht _
  rcases lt_or_gt_of_ne ht with h | h
  · simpa [step, not_lt.mpr h.le] using ramp_deriv_of_neg h
  · simpa [step, h] using ramp_deriv_of_pos h

-- The one-sided derivatives disagree at the interior jump time.
example : ¬ DifferentiableAt ℝ ramp 0 := by
  have hL : HasDerivWithinAt ramp 0 (Iic (0 : ℝ)) 0 := by
    refine (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp [ramp])
    intro t ht
    exact max_eq_left ht
  have hR : HasDerivWithinAt ramp 1 (Ici (0 : ℝ)) 0 := by
    refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp [ramp])
    intro t ht
    exact max_eq_right ht
  have hUL : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) 0 := uniqueDiffOn_Iic _ _ self_mem_Iic
  have hUR : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici _ _ self_mem_Ici
  intro h
  have h₁ := hL.derivWithin hUL
  have h₂ := hR.derivWithin hUR
  have h₃ := (h.hasDerivAt.hasDerivWithinAt (s := Iic (0 : ℝ))).derivWithin hUL
  have h₄ := (h.hasDerivAt.hasDerivWithinAt (s := Ici (0 : ℝ))).derivWithin hUR
  exact zero_ne_one (h₁.symm.trans (h₃.trans (h₄.symm.trans h₂)))

example : ¬ ContinuousAt step 0 := by
  intro h
  have h₀ : Tendsto step (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h' : ContinuousWithinAt step (Ioi 0) 0 := h.continuousWithinAt
    simpa [ContinuousWithinAt, step] using h'
  have h₁ : Tendsto step (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [step, show 0 < s from hs]
  exact zero_ne_one (tendsto_nhds_unique h₀ h₁)

-- The discontinuous witness agrees with the exponential convolution, including at the endpoints.
example : EqOn ramp
    (variationOfConstants (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ) (-1) step 0)
    (Icc (-1) 1) :=
  IsSolution.eqOn (by norm_num) integrableOn_step step_solution
    (isSolution_variationOfConstants (by norm_num) integrableOn_step)

example (A B : ℝ →L[ℝ] ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    variationOfConstants A B (-1) u x₀ (-1) = x₀ := by
  simp [variationOfConstants]

-- Vary the input while keeping the initial value fixed, on an interval not based at zero.
example : 1 ≤ ∫ t in (-1 : ℝ)..1, ‖step t‖ := by
  have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (-1) 1) :=
    integrable_zero ℝ ℝ _
  have hy : IsSolution (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ) (-1) 1
      (fun _ ↦ 0) 0 (fun _ ↦ 0) := by
    refine ⟨(LipschitzWith.const (α := ℝ) (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      rfl, ?_⟩
    filter_upwards with t _
    simpa using hasDerivAt_const t (0 : ℝ)
  have h := IsSolution.norm_sub_le (by norm_num) integrableOn_step hzero step_solution hy
    (t := 1) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
  simpa [ramp, show ‖ContinuousLinearMap.id ℝ ℝ‖ = 1 by simp] using h

-- With zero matrices, the matrix-exponential formula preserves the initial state.
open scoped Matrix.Norms.Operator in
example (u : ℝ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    variationOfConstants (matrixOperator (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (matrixOperator (0 : Matrix (Fin 2) (Fin 2) ℝ)) (-1) u x₀ t = x₀ := by
  rw [matrix_variationOfConstants]
  simp

/-- The product rule in integral form needs only interval integrability: here both integrands
are the discontinuous `step`. -/
example : (1 + ∫ s in (-1 : ℝ)..1, step s) * (2 + ∫ s in (-1 : ℝ)..1, step s) =
    1 * 2 + ∫ s in (-1 : ℝ)..1,
      (step s * (2 + ∫ r in (-1 : ℝ)..s, step r) + (1 + ∫ r in (-1 : ℝ)..s, step r) * step s) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2
    integrableOn_step
  exact add_integral_mul_add_integral 1 2 h h

end MathlibExt.Analysis.ODE.Caratheodory
