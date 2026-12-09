/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.InfinitelyDivisible
public import MathlibExt.Probability.RegularVariation
public import MathlibExt.Probability.StableDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BoundedContinuousFunction
open MathlibExt.Probability.RegularVariation MathlibExt.Probability.StableDistribution

namespace WantedExt.Probability.RegularlyVaryingTailsStableDomain

/-- Quantile normalizer from the combined tail. For a measure `μ` on `ℝ` and `n : ℕ`,
`stableDomainNormalizer μ n` is the infimum of thresholds `x ≥ 0` with
`combinedTail μ x ≤ 1 / n`, when that infimum is positive, and `1` otherwise. -/
noncomputable def stableDomainNormalizer (μ : Measure ℝ) (n : ℕ) : ℝ :=
  let s := sInf {x : ℝ | 0 ≤ x ∧ combinedTail μ x ≤ 1 / (n : ℝ)}
  if 0 < s then s else 1

/-- Truncated-mean centering. For a measure `μ` on `ℝ` and `n : ℕ`,
`stableDomainCentering μ n = n * ∫ y in [-a n, a n], y ∂μ` where `a n` is
`stableDomainNormalizer μ n`. -/
noncomputable def stableDomainCentering (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ∫ y in Set.Icc (-stableDomainNormalizer μ n) (stableDomainNormalizer μ n), y ∂μ

/-- **Regularly varying tails lie in a stable domain of attraction.** Let `μ` be a probability
measure on `ℝ` and `0 < α < 2`. Suppose the combined tail `combinedTail μ` is regularly varying
of index `-α` and `μ` has tail balance `p` for some `p`. With quantile normalizers
`stableDomainNormalizer μ n` and truncated-mean centerings `stableDomainCentering μ n`, there is
a nondegenerate probability measure `G`, stable of index `α`, such that the laws of
`(S n - b n) / a n` (where `S n` has law `Measure.convPow μ n`) converge weakly to `G`: for every
bounded continuous `f : ℝ → ℝ`, integrals of `f` against the normalized laws tend to the integral
of `f` against `G`. In particular `μ` is in the domain of attraction of index `α`.

Sources: X. Gabaix, "The granular origins of aggregate fluctuations", NBER Working Paper 15286,
August 2009, Appendix A, Theorem 5 (Lévy's theorem, stated after R. Durrett, _Probability: Theory
and Examples_, 2nd edition, 1996, p. 153), page 29. Published version: _Econometrica_
79(3):733–772, 2011, https://doi.org/10.3982/ECTA8769. -/
public theorem_wanted stableDomainOfAttraction_of_regularlyVaryingTails
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (hRV : IsRegularlyVarying (combinedTail μ) (-α))
    (hTB : ∃ p : ℝ, HasTailBalance μ p) :
    ∃ G : Measure ℝ, IsProbabilityMeasure G ∧ IsStable G α ∧ IsNondegenerate G ∧
      (∀ f : ℝ →ᵇ ℝ,
        Tendsto
          (fun n => ∫ x, f x ∂(Measure.map
            (fun y => (y - stableDomainCentering μ n) / stableDomainNormalizer μ n)
            (Measure.convPow μ n)))
          atTop (𝓝 (∫ x, f x ∂G))) ∧
      InDomainOfAttractionIndex μ α

end WantedExt.Probability.RegularlyVaryingTailsStableDomain
