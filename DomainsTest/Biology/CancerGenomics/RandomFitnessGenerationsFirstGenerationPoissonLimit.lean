/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.RandomFitnessGenerationsFirstGenerationPoissonLimit

/-!
# Poisson limit of the first generation for a nonconstant fitness density

These examples specialize
`WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted.firstGeneration_poisson_limit`
to `V₀ = 1`, `a₀ = 2`, `d₀ = 1`, `u₁ = 1`, `b = 1` and the nonconstant density `g(x) = x + 1`,
which is bounded by `2` on `[0, 1]` and has `g(1) = 2 > 0`; then `λ₀ = 1` and `α = 1 / 2`.
They check the first statement at `z = 4`, derive that for every `z > 0` the expected number of
clones contributing more than `z` converges to the mean measure `μ(z, ∞)` of the limiting
Poisson process, and derive from the second statement that any two limits in distribution of
`S(t) Z₁(t)` have the same Laplace transform at every `θ ≥ 0`.

## References

* R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
  progression with random fitness values*, Theoretical Population Biology 78 (2010), 54–66,
  <https://doi.org/10.1016/j.tpb.2010.05.001>; arXiv:1003.1927 (numbering of the preprint):
  Section 1.1, Theorem 3; proof in Section 3.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted

namespace DomainsTest.Biology.CancerGenomics.RandomFitnessGenerationsFirstGenerationPoissonLimit

private theorem tail_four :
    Tendsto (fun t : ℝ => firstClusterIntensity 1 2 1 1 1 (fun x => x + 1) t
        {n : ℕ | 4 < firstScale 2 1 1 t * n}) atTop
      (𝓝 (ENNReal.ofReal (poissonConst 2 2 1 1 * 4 ^ (-(1 / 2 : ℝ))))) := by
  have h := (firstGeneration_poisson_limit (V₀ := 1) (a₀ := 2) (d₀ := 1) (u₁ := 1) (b := 1)
    (G := 2) (g := fun x => x + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by fun_prop) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (by fun_prop) (by norm_num)).1 4 (by norm_num)
  norm_num at h ⊢
  exact h

private theorem tail_eq_poissonMeanMeasure {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t : ℝ => firstClusterIntensity 1 2 1 1 1 (fun x => x + 1) t
        {n : ℕ | z < firstScale 2 1 1 t * n}) atTop
      (𝓝 (poissonMeanMeasure (poissonConst 2 2 1 1) (1 / 2) (Ioi z))) := by
  have hA : 0 ≤ poissonConst 2 2 1 1 := by
    unfold poissonConst
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / (1 + 1))
    positivity
  rw [poissonMeanMeasure_Ioi (by norm_num) hA hz]
  have h := (firstGeneration_poisson_limit (V₀ := 1) (a₀ := 2) (d₀ := 1) (u₁ := 1) (b := 1)
    (G := 2) (g := fun x => x + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by fun_prop) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (by fun_prop) (by norm_num)).1 z hz
  norm_num at h ⊢
  exact h

private theorem laplace_eq_of_tendsto {V V' : Measure ℝ} [IsProbabilityMeasure V]
    [IsProbabilityMeasure V']
    (hV : ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale 2 1 1 t * n)
      ∂(firstGenerationLaw 1 2 1 1 1 (fun x => x + 1) t)) atTop (𝓝 (∫ v, φ v ∂V)))
    (hV' : ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale 2 1 1 t * n)
      ∂(firstGenerationLaw 1 2 1 1 1 (fun x => x + 1) t)) atTop (𝓝 (∫ v, φ v ∂V')))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ v, exp (-(θ * v)) ∂V = ∫ v, exp (-(θ * v)) ∂V' := by
  have h := (firstGeneration_poisson_limit (V₀ := 1) (a₀ := 2) (d₀ := 1) (u₁ := 1) (b := 1)
    (G := 2) (g := fun x => x + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by fun_prop) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (by fun_prop) (by norm_num)).2
  rw [h V inferInstance hV θ hθ, h V' inferInstance hV' θ hθ]

end DomainsTest.Biology.CancerGenomics.RandomFitnessGenerationsFirstGenerationPoissonLimit
