/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.EndpointDamping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # A multiplier can cancel oscillation at just one end of an interval -/

open Real Set Filter Topology Bornology

namespace EndpointDampingTest

private noncomputable def osc (x : ℝ) : ℝ := cos x⁻¹

private theorem hc : ContinuousOn osc (Ioo 0 1) := continuous_cos.comp_continuousOn
  (continuousOn_id.inv₀ fun _ hx ↦ hx.1.ne')

private theorem hb : IsBounded (osc '' Ioo 0 1) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩

-- The factor x damps oscillation at zero. It is nonzero at one, where the input has a limit.
example : UniformContinuousOn (fun x : ℝ ↦ x * osc x) (Ioo 0 1) := by
  apply (uniformContinuousOn_weight_mul_iff zero_lt_one (w := id) continuousOn_id hc hb).2
  refine ⟨Or.inl rfl, Or.inr ⟨osc 1, ?_⟩⟩
  have h : ContinuousAt osc 1 := continuous_cos.continuousAt.comp
    (continuousAt_id.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  exact h.tendsto.mono_left nhdsWithin_le_nhds

-- When the weight is nonzero at one, uniform continuity of the product forces a left limit there.
example {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1)) (hbd : IsBounded (f '' Ioo 0 1))
    (h : UniformContinuousOn (fun x : ℝ ↦ x * f x) (Ioo 0 1)) : ∃ v, Tendsto f (𝓝[<] 1) (𝓝 v) := by
  have he := (uniformContinuousOn_weight_mul_iff zero_lt_one (w := id) continuousOn_id hf hbd).1 h
  exact he.2.resolve_left (by norm_num)

-- The textbook weight handles the same oscillatory input without assigning endpoint values.
example : UniformContinuousOn (fun x : ℝ ↦ x * (1 - x) * cos x⁻¹) (Ioo 0 1) :=
  uniformContinuousOn_quadratic_weight_mul hc hb

-- Vanishing at both ends suffices on the translated interval [2,4].
example (f : ℝ → ℝ) (hf : ContinuousOn f (Ioo 2 4)) (hbd : IsBounded (f '' Ioo 2 4)) :
    UniformContinuousOn (fun x : ℝ ↦ (x - 2) * (4 - x) * f x) (Ioo 2 4) := by
  apply (uniformContinuousOn_weight_mul_forall_iff (by norm_num : (2 : ℝ) < 4)
    (w := fun x ↦ (x - 2) * (4 - x)) (by fun_prop)).2 _ f hf hbd
  exact ⟨by norm_num, by norm_num⟩

-- Vanishing only at the left endpoint is not enough for every input.
example : ¬ ∀ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) → IsBounded (f '' Ioo 0 1) →
    UniformContinuousOn (fun x ↦ x * f x) (Ioo 0 1) := by
  intro h
  have h₁ := ((uniformContinuousOn_weight_mul_forall_iff zero_lt_one (w := id)
    continuousOn_id).1 h).2
  norm_num at h₁

end EndpointDampingTest
