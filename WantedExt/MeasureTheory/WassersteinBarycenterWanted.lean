/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Wasserstein barycenter of probability measures: wanted definition

The Wasserstein barycenter of finitely many Borel probability measures with finite
second moments on `ℝᵈ`: the Fréchet mean minimizing the weighted average squared
quadratic Wasserstein distance.
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

@[expose] public section

namespace WantedExt.MeasureTheory.WassersteinBarycenterWanted

/-- A Borel probability measure `μ` on `ℝᵈ` has finite second moment: the integral of `‖x‖²`
with respect to `μ` is finite. -/
def HasFiniteSecondMoment {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) < ⊤

/-- The barycenter functional of probability measures `μ₁, …, μₘ` on `ℝᵈ` with weights
`λ₁, …, λₘ`, evaluated at `ν`: the weighted sum `∑ᵢ λᵢ W₂(ν, μᵢ)²`, with `W₂` the
quadratic Wasserstein distance. -/
noncomputable def barycenterFunctional {d m : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μs : Fin m → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (w : Fin m → ℝ)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (w i) * (wasserstein 2 ν (μs i)) ^ 2

/-- **Wasserstein barycenter of probability measures.** Let `d ≥ 1`, `m ≥ 1`, let
`μ₁, …, μₘ ∈ 𝓟₂(ℝᵈ)` be Borel probability measures with finite second moments, and let
weights `λ₁, …, λₘ > 0` satisfy `∑ᵢ λᵢ = 1`. A probability measure `μ̄ ∈ 𝓟₂(ℝᵈ)` is a
Wasserstein barycenter of `(μ₁, …, μₘ)` with weights `(λ₁, …, λₘ)` if it minimizes the
barycenter functional `ν ↦ ∑ᵢ λᵢ W₂²(ν, μᵢ)` over `ν ∈ 𝓟₂(ℝᵈ)`
(M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*,
SIAM J. Math. Anal. 43(2) (2011), 904–924, §1, (1.1), and §2, (2.1)–(2.2),
https://doi.org/10.1137/100805741). -/
public def_wanted IsWassersteinBarycenter {d m : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [BorelSpace (EuclideanSpace ℝ (Fin d))]
    (μs : Fin m → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (w : Fin m → ℝ)
    (μbar : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    { P : Prop //
      P ↔ (1 ≤ d ∧ 1 ≤ m ∧
        (∀ i, HasFiniteSecondMoment (μs i)) ∧
        (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧
        HasFiniteSecondMoment μbar ∧
        ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
          HasFiniteSecondMoment ν →
            barycenterFunctional μs w μbar ≤ barycenterFunctional μs w ν) }

end WantedExt.MeasureTheory.WassersteinBarycenterWanted
