/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Wilcoxon signed-rank test: exact null law and moments

For paired differences `D_1, …, D_n`, rank the absolute values `|D_i|` from `1` to `n` and let
`W⁺` be the sum of the ranks of the positive differences. Wilcoxon's null hypothesis is that the
differences are normally distributed about zero. More generally, if the differences are
independent, each with a continuous law symmetric about `0`, then the signs are independent fair
coins independent of the absolute values, so `W⁺` has the law of `∑_{j = 1}^n j B_j` for
independent fair Bernoulli `B_j`: `P(W⁺ = t) = c_n(t) / 2ⁿ`, where `c_n(t)` is the number of subsets
of `{1, …, n}` with sum `t` (partitions of `t` into distinct parts at most `n`). The law does not
depend on the distribution of the differences, has mean `n(n + 1)/4` and variance
`n(n + 1)(2n + 1)/24`, and is symmetric about its mean. For `15` pairs, it gives
`P(W⁺ ≤ 24) = 676 / 32768`.

The continuous symmetric null generalizes Wilcoxon's normal null; ties and the unpaired test are
not treated.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945)
80–83.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.Measurement.Scales
public import MathlibExt.Probability.Statistics.WilcoxonSignedRank
public import MathlibExt.Probability.Statistics.WilcoxonSignOrbit
public import MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments

@[expose] public section

namespace WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.Measurement (sampleRank)
open MathlibExt.Probability.Statistics
open WilcoxonSignOrbit (signedRankStatistic)

/-- **Number of subsets with a given sum.** Moved to
`MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments.subsetSumCount`. -/
@[deprecated MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments.subsetSumCount
  (since := "2026-12-02")]
def subsetSumCount := MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments.subsetSumCount

/-- **Moments and symmetry of the null law.** Moved to
`MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments.subsetSum_moments_symm`. -/
@[deprecated MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments.subsetSum_moments_symm
  (since := "2026-12-02")]
alias subsetSum_moments_symm :=
  MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments.subsetSum_moments_symm

/-- **Wilcoxon's normal null.** Let `μ` be a probability measure, `σ² > 0`, and
`D_1, …, D_n : Ω → ℝ` independent measurable random variables, each Gaussian with mean `0` and
variance `σ²`. Then for every `t`, `P(W⁺ = t) = c_n(t) / 2ⁿ`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83.
-/
public theorem_wanted measureReal_signedRankStatistic_eq_of_gaussian {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ) (σsq : NNReal) (hσ : 0 < σsq)
    (hlaw : ∀ i, μ.map (D i) = gaussianReal 0 σsq) (t : ℕ) :
    μ.real {ω | signedRankStatistic (fun i => D i ω) = t} =
      WilcoxonSubsetSumMoments.subsetSumCount n t / (2 : ℝ) ^ n

/-- The signed-rank statistic, now defined in the Wilcoxon sign-orbit library. -/
@[deprecated MathlibExt.Probability.Statistics.WilcoxonSignOrbit.signedRankStatistic
  (since := "2026-12-02")]
noncomputable alias signedRankStatistic :=
  MathlibExt.Probability.Statistics.WilcoxonSignOrbit.signedRankStatistic

/-- The continuous symmetric null law, now proved in the Wilcoxon sign-orbit library. -/
@[deprecated MathlibExt.Probability.Statistics.WilcoxonSignOrbit.measureReal_signedRankStatistic_eq
  (since := "2026-12-02")]
alias measureReal_signedRankStatistic_eq :=
  MathlibExt.Probability.Statistics.WilcoxonSignOrbit.measureReal_signedRankStatistic_eq

end WantedExt.Probability.Statistics.WilcoxonSignedRankWanted
