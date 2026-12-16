/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SingularityTypes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Field.Lemmas

open Set
open scoped Topology

private def puncturedPlane : Set ℂ := ({0} : Set ℂ)ᶜ

private theorem puncturedBall_subset (r : ℝ) :
    Metric.ball (0 : ℂ) r \ {0} ⊆ puncturedPlane := fun _ hz ↦ hz.2

private theorem ball_not_subset (r : ℝ) (hr : 0 < r) :
    ¬ Metric.ball (0 : ℂ) r ⊆ puncturedPlane := by
  intro h
  have hz := h (Metric.mem_ball_self hr)
  simp [puncturedPlane] at hz

example : ¬ Complex.HasIsolatedSingularityAt (fun _ : ℂ ↦ (1 : ℂ)) univ 0 := by
  intro h
  exact h.2 ⟨1, zero_lt_one, subset_univ _, differentiableOn_const 1⟩

example : Complex.HasRemovableSingularityAt (fun _ : ℂ ↦ (1 : ℂ)) puncturedPlane 0 := by
  refine ⟨⟨⟨1, zero_lt_one, puncturedBall_subset 1, differentiableOn_const 1⟩, ?_⟩, ?_⟩
  · rintro ⟨r, hr, h, _⟩
    exact ball_not_subset r hr h
  · exact ⟨1, zero_lt_one, puncturedBall_subset 1, fun _ ↦ 1, differentiableOn_const 1,
      fun _ _ ↦ rfl⟩

example : Complex.HasPoleAt (fun z : ℂ ↦ z⁻¹) puncturedPlane 0 := by
  refine ⟨⟨⟨1, zero_lt_one, puncturedBall_subset 1, ?_⟩, ?_⟩, ?_⟩
  · intro z hz
    exact (hasDerivAt_inv (by simpa using hz.2)).differentiableAt.differentiableWithinAt
  · rintro ⟨r, hr, h, _⟩
    exact ball_not_subset r hr h
  · exact tendsto_norm_cobounded_atTop.comp Filter.tendsto_inv₀_nhdsNE_zero

example {f : ℂ → ℂ} {domain : Set ℂ} {c : ℂ}
    (h : Complex.HasEssentialSingularityAt f domain c) :
    ¬ Complex.HasRemovableSingularityAt f domain c ∧ ¬ Complex.HasPoleAt f domain c := h.2
