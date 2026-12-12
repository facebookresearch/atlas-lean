/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EstimableLinearFunction

/-!
# Estimability for a nonzero rank-deficient design

`MathlibExtTest.Probability.EstimableLinearFunction.design` has the single row `[1, 1]`.
`MathlibExtTest.Probability.EstimableLinearFunction.model` is the Dirac law at its fitted mean.
`MathlibExtTest.Probability.EstimableLinearFunction.model_probability`,
`MathlibExtTest.Probability.EstimableLinearFunction.response_integrable`, and
`MathlibExtTest.Probability.EstimableLinearFunction.response_mean` establish the model hypotheses.
The tests verify all three equivalent properties for the sum contrast and their failure for
the first-coordinate contrast, using two distinct coefficient vectors with the same mean.
-/

open MeasureTheory
open scoped Matrix
open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
open WantedExt.Probability.EstimableLinearFunction

namespace MathlibExtTest.Probability.EstimableLinearFunction

private def design : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 1

private noncomputable def model (β : Fin 2 → ℝ) : Measure (Fin 1 → ℝ) :=
  Measure.dirac (design *ᵥ β)

private theorem model_probability (β : Fin 2 → ℝ) : IsProbabilityMeasure (model β) := by
  unfold model
  infer_instance

private theorem response_integrable (β : Fin 2 → ℝ) (i : Fin 1) :
    Integrable (fun ω : Fin 1 → ℝ ↦ ω i) (model β) := by
  exact integrable_dirac (by simp)

private theorem response_mean (β : Fin 2 → ℝ) :
    vectorMean (model β) id = design *ᵥ β := by
  ext i
  simp [vectorMean, model]

example : IsEstimable model id ![1, 1] ∧
    (∃ w : Fin 1 → ℝ, designᵀ *ᵥ w = ![1, 1]) ∧
    (∀ β γ : Fin 2 → ℝ, design *ᵥ β = design *ᵥ γ →
      ![1, 1] ⬝ᵥ β = ![1, 1] ⬝ᵥ γ) := by
  have criterion := estimableLinearFunction design ![1, 1] model id
    model_probability response_integrable response_mean
  have certificate : ∃ w : Fin 1 → ℝ, designᵀ *ᵥ w = ![1, 1] := by
    refine ⟨fun _ ↦ 1, ?_⟩
    simp [funext_iff, design, Matrix.mulVec, dotProduct, Fin.forall_fin_two]
  exact ⟨criterion.1.mpr certificate, certificate, criterion.2.mp certificate⟩

example : ¬ IsEstimable model id ![1, 0] ∧
    ¬ (∃ w : Fin 1 → ℝ, designᵀ *ᵥ w = ![1, 0]) ∧
    ¬ (∀ β γ : Fin 2 → ℝ, design *ᵥ β = design *ᵥ γ →
      ![1, 0] ⬝ᵥ β = ![1, 0] ⬝ᵥ γ) := by
  have criterion := estimableLinearFunction design ![1, 0] model id
    model_probability response_integrable response_mean
  have failure : ¬ (∀ β γ : Fin 2 → ℝ, design *ᵥ β = design *ᵥ γ →
      ![1, 0] ⬝ᵥ β = ![1, 0] ⬝ᵥ γ) := by
    intro h
    have hfit : design *ᵥ ![1, 0] = design *ᵥ ![0, 1] := by
      ext i
      simp [design, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hcontrast := h ![1, 0] ![0, 1] hfit
    simp [dotProduct, Fin.sum_univ_succ] at hcontrast
  have no_certificate := fun h ↦ failure (criterion.2.mp h)
  exact ⟨fun h ↦ no_certificate (criterion.1.mp h), no_certificate, failure⟩

end MathlibExtTest.Probability.EstimableLinearFunction
