/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationMartingaleProblem

/-! Tests for the martingale problem of the Wright–Fisher diffusion with selection and two-way
mutation: non-vacuity witnesses (the process frozen at `0` solves it when there is no mutation
towards the counted allele, `θ₁ = 0`, and the process frozen at `1` when `θ₂ = 0`), the witness
for the hypotheses of the Moran diffusion-approximation statement without immigration, the
reduction to the selection-only martingale problem, and a check that the definition is not
trivially satisfied (the process frozen at `0` is not a solution when `θ₁ ≠ 0`). -/

open MeasureTheory Set
open scoped NNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.SelectionMutationMartingaleProblem

open MathlibExt.Biology.PopulationGenetics.Diffusion (selectionMutationGenerator)
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
  (IsWrightFisherSolution)
open Domains.Biology.PopulationGenetics.Diffusion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Non-vacuity witness: without mutation towards the counted allele (`θ₁ = 0`) the process
frozen at `0` solves the martingale problem, for every selection `α`, mutation rate `θ₂`,
filtration and measure, because the generator vanishes at `0`. -/
theorem isSelectionMutationSolution_const_zero (α θ₂ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) : IsSelectionMutationSolution α 0 θ₂ ℱ μ (fun _ _ => 0) := by
  have hgen : ∀ f : ℝ → ℝ, selectionMutationGenerator α 0 θ₂ f 0 = 0 := fun f => by
    simp [selectionMutationGenerator]
  refine ⟨fun _ _ => ?_, fun _ => continuous_const, stronglyAdapted_const ℱ _, fun f _ => ?_⟩
  · simp
  · have h0 : (fun (t : ℝ≥0) (_ : Ω) =>
        f 0 - f 0 - ∫ s in (0 : ℝ)..(t : ℝ), selectionMutationGenerator α 0 θ₂ f 0) = 0 := by
      funext t ω
      simp [hgen]
    simpa only [h0] using martingale_zero ℝ ℱ μ

/-- Non-vacuity witness: without mutation away from the counted allele (`θ₂ = 0`) the process
frozen at `1` solves the martingale problem, because the generator vanishes at `1`. -/
theorem isSelectionMutationSolution_const_one (α θ₁ : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) : IsSelectionMutationSolution α θ₁ 0 ℱ μ (fun _ _ => 1) := by
  have hgen : ∀ f : ℝ → ℝ, selectionMutationGenerator α θ₁ 0 f 1 = 0 := fun f => by
    simp [selectionMutationGenerator]
  refine ⟨fun _ _ => ?_, fun _ => continuous_const, stronglyAdapted_const ℱ _, fun f _ => ?_⟩
  · simp
  · have h0 : (fun (t : ℝ≥0) (_ : Ω) =>
        f 1 - f 1 - ∫ s in (0 : ℝ)..(t : ℝ), selectionMutationGenerator α θ₁ 0 f 1) = 0 := by
      funext t ω
      simp [hgen]
    simpa only [h0] using martingale_zero ℝ ℱ μ

/-- The hypotheses of the Moran diffusion-approximation statement can be met: without
immigration (`m' = 0`) the process frozen at the start `x = 0` solves the martingale problem with
selection `s' / 2` and mutation rates `m' p = 0` and `m' (1 - p) = 0`. -/
example (s' p : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) :
    IsSelectionMutationSolution (s' / 2) (0 * p) (0 * (1 - p)) ℱ μ (fun _ _ => 0) := by
  simpa using isSelectionMutationSolution_const_zero (s' / 2) 0 ℱ μ

/-- Without mutation the martingale problem is the selection-only one. -/
example (σ : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) :
    IsWrightFisherSolution σ ℱ μ (fun _ _ => 0) :=
  isSelectionMutationSolution_zero_zero_iff.1 (isSelectionMutationSolution_const_zero σ 0 ℱ μ)

/-- The definition is not trivially satisfied: with mutation towards the counted allele
(`θ₁ ≠ 0`) the process frozen at `0` is not a solution under a probability measure. For
`f = id` the process `f (X t) - f (X 0) - ∫₀ᵗ L f (X s) ds` is the deterministic `-θ₁ t / 2`,
whose expectation changes with `t`. -/
theorem not_isSelectionMutationSolution_const_zero {α θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0)
    (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ IsSelectionMutationSolution α θ₁ θ₂ ℱ μ (fun _ _ => 0) := by
  rintro ⟨-, -, -, hmart⟩
  have hgen : selectionMutationGenerator α θ₁ θ₂ id 0 = θ₁ / 2 := by
    simp [selectionMutationGenerator]
  have h := (hmart id contDiff_id).setIntegral_eq (i := 0) (j := 1) zero_le_one
    MeasurableSet.univ
  simp only [Measure.restrict_univ, id, sub_self, NNReal.coe_zero, NNReal.coe_one, hgen,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_same,
    zero_sub, integral_const, probReal_univ] at h
  apply hθ₁
  linarith

end DomainsTest.Biology.PopulationGenetics.Diffusion.SelectionMutationMartingaleProblem
