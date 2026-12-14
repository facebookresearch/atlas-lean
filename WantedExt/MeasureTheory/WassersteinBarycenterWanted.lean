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

def HasFiniteSecondMoment {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(μ : Measure (EuclideanSpace ℝ (Fin d))) < ⊤

noncomputable def barycenterFunctional {d m : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μs : Fin m → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (w : Fin m → ℝ)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (w i) * (wasserstein 2 ν (μs i)) ^ 2

/-- **Wasserstein barycenter of probability measures.** Let `d ≥ 1`, `m ≥ 1`, let
`μ₁, …, μₘ ∈ 𝓟₂(ℝᵈ)` be Borel probability measures with finite second moments, and let
weights `λ₁, …, λₘ > 0` satisfy `∑ᵢ λᵢ = 1`. This bundles the predicate "`μbar` is a
Wasserstein barycenter of `μs` with weights `w`": `P` holds exactly when `μbar ∈ 𝓟₂(ℝᵈ)`
and `μbar` minimizes the barycenter functional over `𝓟₂(ℝᵈ)`,
`μbar ∈ argmin_{ν ∈ 𝓟₂(ℝᵈ)} ∑ᵢ wᵢ W₂²(ν, μᵢ)`, where `W₂` is
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein` of order `2` and
finiteness of the second moment is `∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂μ < ⊤`
(M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*,
SIAM J. Math. Anal. 43(2) (2011), 904–924, Section 3,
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
