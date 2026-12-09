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
# Weighted median Mendelian randomization estimator

For `J = n + 1` genetic variants with ratio estimates `β̂_j` ordered by a permutation `σ` and
weights `w_j`, the weighted median estimator of Bowden, Davey Smith, Haycock and Burgess (2016)
places the `j`-th ordered estimate at the midpoint percentile `s_j - w_j / 2`, where `s_j` is the
cumulative weight up to and including it, interpolates linearly between these knots, and reads off
the value at the percentile `1/2`.

## Main definitions

* `cumulativeWeight`, `midpointPercentile`: the cumulative weights and midpoint percentiles.
* `normalizedIVWWeight`: the normalized inverse-variance weights.
* `weightedMedianInterpolant`: the linear interpolation of the ordered estimates.
* `weightedMedianMREstimator`: the interpolated weighted median estimator.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had in
`WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted`, which states
their specification.

## References

* J. Bowden, G. Davey Smith, P. C. Haycock and S. Burgess, *Consistent Estimation in Mendelian
  Randomization with Some Invalid Instruments Using a Weighted Median Estimator*, Genetic
  Epidemiology 40 (2016), 304–314, doi:10.1002/gepi.21965, PMC4849733: Methods, "Weighted Median
  Estimator".
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate ivwWeight)

/-- The sum of the weights `w k` over the zero-based indices `k ≤ j`. -/
noncomputable def cumulativeWeight {J : ℕ} (w : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ k ∈ Finset.Iic j, w k

/-- The midpoint percentile of the variant at the zero-based index `j`: its cumulative weight
minus half its own weight, `cumulativeWeight w j - w j / 2`. Bowden, Davey Smith, Haycock and
Burgess (2016) place the `j`-th ordered ratio estimate at the percentile `100 (s_j - w_j / 2)`;
this is that value divided by 100. -/
noncomputable def midpointPercentile {J : ℕ} (w : Fin J → ℝ) (j : Fin J) : ℝ :=
  cumulativeWeight w j - w j / 2

/-- The normalized inverse-variance weight of variant `j`: its inverse-variance weight
`ivwWeight bX se j` divided by the total `∑ k, ivwWeight bX se k` over all variants (the
standardized weights `w_j = w'_j / ∑_j w'_j` of Bowden, Davey Smith, Haycock and Burgess, 2016). -/
noncomputable def normalizedIVWWeight {J : ℕ} (bX se : Fin J → ℝ) (j : Fin J) : ℝ :=
  ivwWeight bX se j / ∑ k, ivwWeight bX se k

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
