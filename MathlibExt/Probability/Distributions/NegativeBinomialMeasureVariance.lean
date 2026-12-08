/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure

import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial

/-!
# Second moment and variance of the negative binomial measure

For size `θ > 0` and mean `μ ≥ 0`, a count `K` with law `negBinomialMeasure θ μ` has second
moment `E[K²] = μ + μ² / θ + μ²` and variance `Var[K] = μ + μ² / θ`. These are the
measure-level forms of `ProbabilityTheory.hasSum_sq_negBinomialReal` and
`ProbabilityTheory.variance_negBinomial`, next to the mean
`ProbabilityTheory.integral_negBinomialMeasure`.

## Main results

* `integral_natCast_sq_negBinomialMeasure`: for `θ > 0` and `μ ≥ 0`, `E[K²] = μ + μ² / θ + μ²`.
* `variance_natCast_negBinomialMeasure`: for `θ > 0` and `μ ≥ 0`, `Var[K] = μ + μ² / θ`.

## Implementation notes

The second moment comes from `integrable_and_integral_negBinomialMeasure_of_hasSum` and
`hasSum_sq_negBinomialReal`. The variance is the gate `p = 0` of `variance_zinbMeasure`, through
`zinbMeasure_no_dropout` (`MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial`).

## References

* P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
  inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the variance
  formula after Equation (1), https://doi.org/10.1371/journal.pcbi.1003531.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Second moment of the negative binomial measure.** For size `θ > 0` and mean `μ ≥ 0`, the
negative binomial law `negBinomialMeasure θ μ` has second moment `E[K²] = μ + μ² / θ + μ²`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the variance
formula after Equation (1), with size `θ = 1 / φ`, https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem integral_natCast_sq_negBinomialMeasure {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    ∫ k, (k : ℝ) ^ 2 ∂negBinomialMeasure θ μ = μ + μ ^ 2 / θ + μ ^ 2 :=
  (integrable_and_integral_negBinomialMeasure_of_hasSum hθ hμ (fun k => sq_nonneg (k : ℝ))
    (hasSum_sq_negBinomialReal hθ hμ)).2

/-- **Variance of the negative binomial measure.** For size `θ > 0` and mean `μ ≥ 0`, the
negative binomial law `negBinomialMeasure θ μ` has variance `Var[K] = μ + μ² / θ`; it is the gate
`p = 0` of `variance_zinbMeasure`.
Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, the variance
formula after Equation (1), with size `θ = 1 / φ`, https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem variance_natCast_negBinomialMeasure {θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    Var[fun k : ℕ => (k : ℝ); negBinomialMeasure θ μ] = μ + μ ^ 2 / θ := by
  rw [← zinbMeasure_no_dropout hθ hμ, variance_zinbMeasure 0 hθ hμ]
  simp

end ProbabilityTheory
