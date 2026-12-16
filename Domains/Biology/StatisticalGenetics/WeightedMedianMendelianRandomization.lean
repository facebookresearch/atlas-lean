/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The weighted median Mendelian randomization estimator

Cumulative weights, midpoint percentiles, the interpolant through the ordered ratio estimates at
their midpoint percentiles, and the weighted median estimator, its value at `1/2`, of Bowden,
Davey Smith, Haycock and Burgess (2016). These keep the names they had in
`WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted`, which states
their properties and re-exports this module.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)

/-- The sum of the weights `w k` over the zero-based indices `k ≤ j`. -/
noncomputable def cumulativeWeight {J : ℕ} (w : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ k ∈ Finset.Iic j, w k

/-- The midpoint percentile of the variant at the zero-based index `j`: its cumulative weight
minus half its own weight, `cumulativeWeight w j - w j / 2`. Bowden, Davey Smith, Haycock and
Burgess (2016) place the `j`-th ordered ratio estimate at the percentile `100 (s_j - w_j / 2)`;
this is that value divided by 100. -/
noncomputable def midpointPercentile {J : ℕ} (w : Fin J → ℝ) (j : Fin J) : ℝ :=
  cumulativeWeight w j - w j / 2

/-- When the weights are positive, linear interpolation at the midpoint percentiles of `n + 1`
ordered estimates, extended constantly beyond the endpoint knots. For `n = 0`, this is the
constant function `x 0`. -/
noncomputable def weightedMedianInterpolant {n : ℕ} (x w : Fin (n + 1) → ℝ)
    (t : ℝ) : ℝ :=
  x 0 + ∑ j : Fin n,
    (x j.succ - x j.castSucc) *
      (min (max (t - midpointPercentile w j.castSucc) 0)
        (midpointPercentile w j.succ - midpointPercentile w j.castSucc) /
        (midpointPercentile w j.succ - midpointPercentile w j.castSucc))

/-- The interpolated weighted median MR estimator at percentile `1/2`. The permutation `σ`
orders the ratio estimates and carries each variant's weight with its estimate. -/
noncomputable def weightedMedianMREstimator {n : ℕ} (bX bY w : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) : ℝ :=
  weightedMedianInterpolant (fun j => ratioEstimate bX bY (σ j)) (fun j => w (σ j)) (1 / 2)

end WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
