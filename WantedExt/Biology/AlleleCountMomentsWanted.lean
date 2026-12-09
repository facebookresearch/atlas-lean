/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.ShetPosterior
public import Domains.Biology.PopulationGenetics.Haldane
public import MathlibExt.Probability.Distributions.GammaMoments
public import MathlibExt.Probability.Statistics.RobbinsFormula
public import MathlibExt.Probability.Statistics.Measurement.TrueScore

@[expose] public section

namespace WantedExt.Biology.AlleleCountMomentsWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.ShetPosterior
open scoped NNReal

/-- Law of the Poisson rate `n X`: draw a mutation rate `u` from `g`, then draw
`X` with gamma shape `4 Ne κ u` and rate `4 Ne s`. At `u = 0`, use the
degenerate law at zero. The parameters used below have `Ne, s > 0` and `κ ≥ 1`;
the gamma law is supported on nonnegative reals, so `toNNReal` preserves `n X`. -/
noncomputable def alleleCountRateLaw (g : Measure ℝ≥0) (n : ℕ) (Ne s κ : ℝ) :
    Measure ℝ≥0 :=
  g.bind fun u =>
    (if u = 0 then Measure.dirac (0 : ℝ)
      else gammaMeasure (4 * Ne * (κ * (u : ℝ))) (4 * Ne * s)).map
      (fun x => Real.toNNReal ((n : ℝ) * x))

/-- Allele-count moments under the gamma approximation to mutation–selection–drift
balance, with fixed effective population size `Ne > 0`, selection coefficient
`s > 0`, and `n` sampled chromosomes. The nonnegative mutation rate has probability
law `g` and finite second moment (`hg`). Given a rate `u`, the allele frequency has
gamma shape `4 Ne u` and scale `1 / (4 Ne s)`; Mathlib's second gamma parameter is
the rate `4 Ne s`. Zero mutation rates use the degenerate law at zero, the
zero-shape limit. The approximation does not truncate frequencies at one.

The probability count laws `P` and `Pκ` have the Poisson-mixture masses specified
by `hP` and `hPκ`, encoding `K | X ~ Poisson(n X)`. Both counts have finite second
moments. The baseline mean is `n E[u] / s`, and its variance is the sum of sampling,
segregation, and mutation-rate heterogeneity terms. Replacing `u` by `κ u`, for
`κ ≥ 1`, multiplies the mean and the first two variance terms by `κ`, and the
heterogeneity term by `κ²`. Inflation changes the gamma shape, keeping its rate
fixed. The mean identity gives the rate-model comparison for an expansion factor.

Source: V. Seplyarskiy et al., "Hotspots of human mutation point to clonal
expansions in spermatogonia", Nature (2025), Methods, equations (7)–(9),
https://doi.org/10.1038/s41586-025-09579-7. -/
theorem_wanted allele_count_moments_mutation_rate_inflation
    (g : Measure ℝ≥0) [IsProbabilityMeasure g]
    (hg : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 g)
    (n : ℕ) (Ne s κ : ℝ) (hNe : 0 < Ne) (hs : 0 < s) (hκ : 1 ≤ κ)
    (P Pκ : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Pκ]
    (hP : ∀ k, P.real {k} = poissonMixtureMass (alleleCountRateLaw g n Ne s 1) k)
    (hPκ : ∀ k, Pκ.real {k} = poissonMixtureMass (alleleCountRateLaw g n Ne s κ) k) :
    (MemLp (fun k : ℕ => (k : ℝ)) 2 P ∧
      (∫ k, (k : ℝ) ∂P) = balanceMean n (∫ u, (u : ℝ) ∂g) s ∧
      variance (fun k : ℕ => (k : ℝ)) P =
        balanceMean n (∫ u, (u : ℝ) ∂g) s +
        balanceMean n (∫ u, (u : ℝ) ∂g) s * (n / (4 * Ne * s)) +
        (n : ℝ) ^ 2 / s ^ 2 * variance (fun u : ℝ≥0 => (u : ℝ)) g) ∧
    (MemLp (fun k : ℕ => (k : ℝ)) 2 Pκ ∧
      (∫ k, (k : ℝ) ∂Pκ) = κ * balanceMean n (∫ u, (u : ℝ) ∂g) s ∧
      variance (fun k : ℕ => (k : ℝ)) Pκ =
        κ * balanceMean n (∫ u, (u : ℝ) ∂g) s * (1 + n / (4 * Ne * s)) +
        κ ^ 2 * ((n : ℝ) ^ 2 / s ^ 2) * variance (fun u : ℝ≥0 => (u : ℝ)) g)

end WantedExt.Biology.AlleleCountMomentsWanted
