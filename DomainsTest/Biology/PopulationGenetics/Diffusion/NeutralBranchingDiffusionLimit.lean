/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit

/-!
# Tests for the diffusion limit of a neutral multitype branching process

* a one-type process in which every parent has exactly one offspring (`ν = δ₁`, `r = 1`) has the
  offspring vector `W = y` on any probability space, so that `IsOffspringVector` is satisfiable;
* the infinitesimal drift `α xᵢ + ∑ⱼ γⱼᵢ xⱼ` at the one-type system `γ = 0` is `α x`, and for two
  types with `γ = ![![-1, 1], ![1, -1]]` and `α = 0` it is `x₁ - x₀` for the type `0`.
-/

open MeasureTheory ProbabilityTheory Matrix
open Domains.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit

/-- On a one-point probability space every family of functions is independent. -/
theorem iIndepFun_dirac_unit {ι : Type} {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (f : ∀ i, Unit → β i) : iIndepFun f (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmeas : ∀ A : Set Unit, MeasurableSet A := fun A => MeasurableSet.of_discrete
  by_cases h : ∀ i ∈ S, f i () ∈ sets i
  · have h1 : () ∈ ⋂ i ∈ S, f i ⁻¹' sets i := by simpa using h
    rw [Measure.dirac_apply' _ (hmeas _), Set.indicator_of_mem h1]
    refine (Finset.prod_eq_one fun i hi => ?_).symm
    rw [Measure.dirac_apply' _ (hmeas _), Set.indicator_of_mem (by simpa using h i hi)]
    rfl
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    have h1 : () ∉ ⋂ i ∈ S, f i ⁻¹' sets i := by
      intro hmem
      exact hni (by simpa using Set.mem_iInter₂.1 hmem i hi)
    rw [Measure.dirac_apply' _ (hmeas _), Set.indicator_of_notMem h1]
    exact (Finset.prod_eq_zero hi (by
      rw [Measure.dirac_apply' _ (hmeas _), Set.indicator_of_notMem (by simpa using hni)])).symm

/-- A parent with exactly one offspring of the same type leaves `y` offspring: the offspring
vector is satisfiable (on a one-point probability space). -/
example (y : Fin 1 → ℕ) :
    IsOffspringVector (Measure.dirac 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) y (Measure.dirac ())
      (fun _ _ _ => 1) (fun _ _ _ _ => 0) (fun _ _ => y 0) where
  indep := iIndepFun_dirac_unit _
  law_S _ _ := by simp
  law_T i m ℓ j := by
    have hj : j = 0 := Subsingleton.elim _ _
    have hi : i = 0 := Subsingleton.elim _ _
    subst hj hi
    simp
  W_def j ω := by
    have : j = 0 := Subsingleton.elim _ _
    subst this
    simp

/-- The drift of the two-type system with symmetric switching at rate `1` and `α = 0`. -/
example (x : Fin 2 → ℝ) : driftField 0 !![-1, 1; 1, -1] x 0 = x 1 - x 0 := by
  simp [driftField, Fin.sum_univ_two]
  ring

end DomainsTest.Biology.PopulationGenetics.Diffusion.NeutralBranchingDiffusionLimit
