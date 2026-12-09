/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Basic

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.WeightedMedianMRConsistencyWanted

open MeasureTheory Filter
open scoped BigOperators Topology
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
  (weightedMedianMREstimator)

/-- **Consistency of the interpolated weighted median MR estimator under a valid-weight margin.**
With `J = n + 1 ≥ 1` variants fixed and sample size `N → ∞`, let `β̂_j` be the ratio estimate of
variant `j` and `w_j > 0` its normalized weight (`∑ j, w_j = 1`), all depending on `N`, and let
`β̂_WM` be the interpolated weighted median estimator computed from them with the ordering
permutation `σ`. Suppose the weights converge in probability to nonnegative constants `w_j^∞`
summing to `1`, and the ratio estimates of the valid instruments `V` converge in probability to
the true causal effect `β`, while the estimates of the variants outside `V` are arbitrary. If
the valid instruments carry a limiting weight `∑ j ∈ V, w_j^∞ > (1 + max_j w_j^∞) / 2`, witnessed
here by a maximizer `jmax`, then `β̂_WM` converges in probability to `β`. A valid-weight majority
alone does not suffice for the interpolated estimator; the margin above is a general sufficient
condition. The almost-sure positivity, normalization and nonzero-exposure hypotheses follow the
estimator specification and the simple median consistency statement.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965 (PMC4849733),
Web Appendix 1; the general sufficient margin is derived on the planned page. -/
public theorem_wanted tendstoInMeasure_weightedMedianMREstimator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ}
    (Valid : Finset (Fin (n + 1)))
    (β : ℝ)
    (bX bY : ℕ → Fin (n + 1) → Ω → ℝ)
    (w : ℕ → Fin (n + 1) → Ω → ℝ)
    (σ : ℕ → Ω → Equiv.Perm (Fin (n + 1)))
    (wInf : Fin (n + 1) → ℝ)
    (hXne : ∀ (N : ℕ) (j : Fin (n + 1)), ∀ᵐ ω ∂μ, bX N j ω ≠ 0)
    (hwpos : ∀ (N : ℕ) (j : Fin (n + 1)), ∀ᵐ ω ∂μ, 0 < w N j ω)
    (hwsum : ∀ (N : ℕ), ∀ᵐ ω ∂μ, ∑ j, w N j ω = 1)
    (horder : ∀ (N : ℕ) (ω : Ω),
      Monotone (fun j => ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) (σ N ω j)))
    (hwInf_nonneg : ∀ j, 0 ≤ wInf j)
    (hwInf_sum : ∑ j, wInf j = 1)
    (hwConv : ∀ j, TendstoInMeasure μ (fun N ω => w N j ω) atTop (fun _ => wInf j))
    (hValidConv : ∀ j ∈ Valid, TendstoInMeasure μ
      (fun N ω => ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) j) atTop
      (fun _ => β))
    (jmax : Fin (n + 1))
    (hjmax : ∀ j, wInf j ≤ wInf jmax)
    (hmargin : (1 + wInf jmax) / 2 < ∑ j ∈ Valid, wInf j) :
    TendstoInMeasure μ
      (fun N ω => weightedMedianMREstimator (fun k => bX N k ω) (fun k => bY N k ω)
        (fun k => w N k ω) (σ N ω))
      atTop (fun _ => β)

end WantedExt.Biology.StatisticalGenetics.WeightedMedianMRConsistencyWanted
