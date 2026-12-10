/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Kruskal–Wallis test: exact null moments, distribution-freeness and the chi-square limit

`C` samples of sizes `n_i ≥ 1`, `N = ∑ n_i`, are pooled and ranked `1, …, N`. With `R_i` the rank
sum of sample `i`, the Kruskal–Wallis statistic is
`H = 12 / (N (N + 1)) ∑ R_i² / n_i - 3 (N + 1) = 12 / (N (N + 1)) ∑ n_i (R_i / n_i - (N + 1)/2)²`.
Under the null hypothesis the rank vector is uniformly distributed over the `N!` permutations of
`(1, …, N)`. Then `E H = C - 1`,
`Var H = 2 (C - 1) - 2 (3C² - 6C + N (2C² - 6C + 1)) / (5 N (N + 1)) - (6/5) ∑ 1 / n_i`, and
`0 ≤ H ≤ (N³ - ∑ n_i³) / (N (N + 1))`, the maximum being attained when every sample occupies
consecutive ranks. For two samples `H = 12 (R_1 - n_1 (N + 1)/2)² / ((N + 1) n_1 (N - n_1))`. For
independent observations with a common continuous law the null law of `H` does not depend on
that law, and if `n_i / N → ν_i > 0` for every `i`, `H` converges in distribution to the
chi-square law with `C - 1` degrees of freedom.

Here the samples are given by an assignment `g` of the `N` positions to the `C` samples, and the
ranks by a permutation `σ` of the positions (`σ k + 1` is the rank at position `k`).

Sources: W. H. Kruskal and W. A. Wallis, "Use of ranks in one-criterion variance analysis",
J. Amer. Statist. Assoc. 47 (1952) 583–621; W. H. Kruskal, "A nonparametric test for the several
sample problem", Ann. Math. Statist. 23 (1952) 525–540, Sections 3, 4, 6 and 7.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Statistics.KruskalWallisBounds
public import MathlibExt.Probability.Statistics.KruskalWallisDistributionFree
public import MathlibExt.Probability.Statistics.KruskalWallisVariance
public import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
public import MathlibExt.Probability.Statistics.Measurement.Scales

@[expose] public section

namespace WantedExt.Probability.Statistics.KruskalWallisWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.Measurement (sampleRank)
open MathlibExt.Probability.Statistics

variable {C N : ℕ}

/-- **Average over rankings.** Moved to
`MathlibExt.Probability.Statistics.KruskalWallis.permAverage`. -/
@[deprecated MathlibExt.Probability.Statistics.KruskalWallis.permAverage
  (since := "2026-12-01")]
noncomputable alias permAverage := MathlibExt.Probability.Statistics.KruskalWallis.permAverage

/-- **Null moments of the rank sums.** Moved to
`MathlibExt.Probability.Statistics.KruskalWallis.rankSum_moments`. -/
@[deprecated MathlibExt.Probability.Statistics.KruskalWallis.rankSum_moments
  (since := "2026-12-01")]
alias rankSum_moments := MathlibExt.Probability.Statistics.KruskalWallis.rankSum_moments

/-- **The chi-square limit.** Let `C ≥ 2`, and for each `m` let `g m` be
an assignment of `N_m` positions to `C` samples of sizes `n_i(m)`, with `N_m → ∞` and
`n_i(m) / N_m → ν_i > 0` for every `i`. Then under the uniform law on rankings, the Kruskal–Wallis
statistic converges in distribution to the chi-square law with `C - 1` degrees of freedom: for
every bounded continuous `f : ℝ → ℝ`, the null mean of `f(H)` tends to `∫ f dχ²_{C-1}`.

Sources: W. H. Kruskal, "A nonparametric test for the several sample problem", Ann. Math. Statist.
23 (1952) 525–540, pp. 527–528, Section 4 (via the Wald–Wolfowitz permutation central limit
theorem). -/
public theorem_wanted tendsto_kruskalWallis_chiSquare (hC : 2 ≤ C) (Nm : ℕ → ℕ)
    (g : (m : ℕ) → Fin (Nm m) → Fin C) (ν : Fin C → ℝ) (hν : ∀ i, 0 < ν i)
    (hNm : Tendsto Nm atTop atTop)
    (hfrac : ∀ i, Tendsto (fun m => (sampleSize (g m) i : ℝ) / Nm m) atTop (𝓝 (ν i)))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m => KruskalWallis.permAverage (fun σ => f (kruskalWallis (g m) σ))) atTop
      (𝓝 (∫ x, f x ∂(chiSquareMeasure (C - 1))))

/-- The distribution-free law, now proved in the Kruskal–Wallis library. -/
@[deprecated MathlibExt.Probability.Statistics.KruskalWallis.kruskalWallis_distributionFree
  (since := "2026-12-02")]
alias kruskalWallis_distributionFree :=
  MathlibExt.Probability.Statistics.KruskalWallis.kruskalWallis_distributionFree

/-- The null mean and variance, now proved in the Kruskal–Wallis library. -/
@[deprecated MathlibExt.Probability.Statistics.KruskalWallis.kruskalWallis_mean_variance
  (since := "2026-12-02")]
alias kruskalWallis_mean_variance :=
  MathlibExt.Probability.Statistics.KruskalWallis.kruskalWallis_mean_variance

end WantedExt.Probability.Statistics.KruskalWallisWanted
