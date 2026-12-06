/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasureVariance

/-!
# Tests for `MathlibExt.Probability.Distributions.NegativeBinomialMeasureVariance`

The second moment and the variance are tested for `negBinomialMeasure 2 3` (second moment
`33 / 2`, variance `15 / 2`, not the Poisson variance `3`), for the fractional size `1 / 2` with
mean `3 / 2` (variance `6`), and for mean `0`, where the law is the point mass at `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.NegativeBinomialMeasureVariance

/-- **Moments of `NB(2, 3)`.** The second moment is `3 + 9 / 2 + 9 = 33 / 2` and the variance is
`3 + 9 / 2 = 15 / 2`, which is not the Poisson variance `3`. -/
example : ∫ k, (k : ℝ) ^ 2 ∂negBinomialMeasure 2 3 = 33 / 2 ∧
    Var[fun k : ℕ => (k : ℝ); negBinomialMeasure 2 3] = 15 / 2 ∧
    Var[fun k : ℕ => (k : ℝ); negBinomialMeasure 2 3] ≠ 3 := by
  rw [integral_natCast_sq_negBinomialMeasure (by norm_num) (by norm_num),
    variance_natCast_negBinomialMeasure (by norm_num) (by norm_num)]
  norm_num

/-- **Fractional size.** At size `1 / 2` and mean `3 / 2` the variance is
`3 / 2 + (9 / 4) / (1 / 2) = 6` and the second moment is `6 + 9 / 4 = 33 / 4`. -/
example : Var[fun k : ℕ => (k : ℝ); negBinomialMeasure (1 / 2) (3 / 2)] = 6 ∧
    ∫ k, (k : ℝ) ^ 2 ∂negBinomialMeasure (1 / 2) (3 / 2) = 33 / 4 := by
  rw [variance_natCast_negBinomialMeasure (by norm_num) (by norm_num),
    integral_natCast_sq_negBinomialMeasure (by norm_num) (by norm_num)]
  norm_num

/-- **Mean zero.** At size `2` and mean `0` the second moment and the variance are `0`. -/
example : ∫ k, (k : ℝ) ^ 2 ∂negBinomialMeasure 2 0 = 0 ∧
    Var[fun k : ℕ => (k : ℝ); negBinomialMeasure 2 0] = 0 := by
  rw [integral_natCast_sq_negBinomialMeasure (by norm_num) le_rfl,
    variance_natCast_negBinomialMeasure (by norm_num) le_rfl]
  norm_num

end MathlibExtTest.Probability.Distributions.NegativeBinomialMeasureVariance
