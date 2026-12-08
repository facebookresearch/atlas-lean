/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate ivwWeight)
open WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
  (simpleMedianMREstimator)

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

/-- **Midpoint percentiles and interpolant of the weighted median Mendelian randomization
estimator.** For `J = n + 1 ≥ 1` variants, let `σ` be a fixed ordering of their ratio
estimates, allowing any fixed order among ties. With positive normalized weights, the midpoint
percentiles bracket `1/2` and are strictly increasing. The interpolant is continuous on the
interval between the endpoint percentiles, passes through each ordered ratio estimate, and is
linear on every adjacent-knot interval. The weighted median estimator is its value at `1/2`;
equal weights recover the simple median MR estimator, including both odd and even numbers of
variants.

The nonzero exposure hypothesis ensures genuine ratios rather than the value 0 that a zero
denominator gives. Weights are otherwise arbitrary; `normalizedIVWWeight bX se` is the choice
Bowden et al. suggest when the outcome standard errors are positive. The case `n = 0` has a
singleton interpolation interval and the estimator is the sole ratio estimate.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965. -/
public theorem_wanted weightedMedianMREstimator_spec
    {n : ℕ} (bX bY w : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (hXne : ∀ j, bX j ≠ 0)
    (horder : Monotone (fun j => ratioEstimate bX bY (σ j)))
    (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) :
    let x := fun j => ratioEstimate bX bY (σ j)
    let v := fun j => w (σ j)
    let p := midpointPercentile v
    let F := weightedMedianInterpolant x v
    p 0 = v 0 / 2 ∧ p 0 ≤ 1 / 2 ∧
    p (Fin.last n) = 1 - v (Fin.last n) / 2 ∧ 1 / 2 ≤ p (Fin.last n) ∧
    StrictMono p ∧
    ContinuousOn F (Set.Icc (p 0) (p (Fin.last n))) ∧
    (∀ j, F (p j) = x j) ∧
    (∀ (j : Fin n) (t : ℝ), t ∈ Set.Icc (p j.castSucc) (p j.succ) →
      F t = x j.castSucc + (t - p j.castSucc) / (p j.succ - p j.castSucc) *
        (x j.succ - x j.castSucc)) ∧
    weightedMedianMREstimator bX bY w σ = F (1 / 2) ∧
    ((∀ j, w j = 1 / ((n + 1 : ℕ) : ℝ)) →
      weightedMedianMREstimator bX bY w σ = simpleMedianMREstimator bX bY)

end WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
