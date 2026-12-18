/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDESquareRootMoments

/-! Tests for the moments of the square-root-noise biomarker SDE: the second moment of a
solution, the nonnegativity of the variance curve along a solution, the mean without shedding,
and the linear variance growth `σ² c₀ t` of the pure Feller diffusion `dC = σ √C dW`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
open WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.BiomarkerSheddingSDESquareRootMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The second moment of a square-root-noise solution is `sqrtVariance + meanCurve²`. -/
example (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (η σ : ℝ) {C : ℝ≥0 → Ω → ℝ} (hC : IsSolutionFrom P F W f η (fun y ↦ σ * √y) 0 c₀ C)
    (t : ℝ≥0) :
    ∫ ω, C t ω ^ 2 ∂P = sqrtVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2 := by
  obtain ⟨hL, hm, hv⟩ := squareRoot_moments hW hWF hInd hf hf0 hc₀ η σ hC t
  have h := variance_eq_sub hL
  rw [hv, hm] at h
  simp only [Pi.pow_apply] at h
  linarith

/-- Along any square-root-noise solution the variance curve is nonnegative. -/
example (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (η σ : ℝ) {C : ℝ≥0 → Ω → ℝ} (hC : IsSolutionFrom P F W f η (fun y ↦ σ * √y) 0 c₀ C)
    (t : ℝ≥0) :
    0 ≤ sqrtVariance σ η c₀ f t := by
  rw [← (squareRoot_moments hW hWF hInd hf hf0 hc₀ η σ hC t).2.2]
  exact variance_nonneg _ _

/-- Without shedding the mean decays exponentially: `E[C t] = c₀ e^{-η t}`. -/
example (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (η σ : ℝ) {C : ℝ≥0 → Ω → ℝ}
    (hC : IsSolutionFrom P F W (fun _ ↦ 0) η (fun y ↦ σ * √y) 0 c₀ C) (t : ℝ≥0) :
    ∫ ω, C t ω ∂P = c₀ * Real.exp (-η * t) := by
  rw [(squareRoot_moments hW hWF hInd continuous_const (fun _ _ ↦ le_rfl) hc₀ η σ hC t).2.1]
  simp [meanCurve]

/-- The pure Feller diffusion `dC = σ √C dW`, `C 0 = c₀`, keeps its mean `c₀` and its variance
grows linearly, `Var[C t] = σ² c₀ t`. -/
example (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (σ : ℝ) {C : ℝ≥0 → Ω → ℝ}
    (hC : IsSolutionFrom P F W (fun _ ↦ 0) 0 (fun y ↦ σ * √y) 0 c₀ C) (t : ℝ≥0) :
    ∫ ω, C t ω ∂P = c₀ ∧ variance (C t) P = σ ^ 2 * c₀ * t := by
  obtain ⟨-, hm, hv⟩ :=
    squareRoot_moments hW hWF hInd continuous_const (fun _ _ ↦ le_rfl) hc₀ 0 σ hC t
  refine ⟨by simp [hm, meanCurve], ?_⟩
  rw [hv]
  simp [sqrtVariance, meanCurve]
  ring

end DomainsTest.Biology.CancerGenomics.BiomarkerSheddingSDESquareRootMoments
