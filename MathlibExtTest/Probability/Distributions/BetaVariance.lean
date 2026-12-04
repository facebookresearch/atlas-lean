/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaVariance

/-!
# Tests for the variance of the beta law and beta-function ratios

The ratio `B(2, 2) / B(1, 1) = 1/6`; the uniform-prior beta-binomial mass `1/3` through the
beta-function form; the zero mass of an impossible count, by evaluating `betaBinomialPMF` directly;
and the variances of `Beta(1, 1)` and `Beta(2, 3)`, the first of which differs from the Bernoulli
variance `1/4` of its mean.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.BetaVariance

/-- `B(2, 2) / B(1, 1) = 1 · 1 / (2 · 3) = 1/6`. -/
example : beta (1 + ((1 : ℕ) : ℝ)) (1 + ((1 : ℕ) : ℝ)) / beta 1 1 = 1 / 6 := by
  rw [beta_add_nat_div_beta one_pos one_pos]
  simp [ascPochhammer_succ_eval]
  norm_num

/-- Under the uniform law `Beta(1, 1)`, one success in two trials has probability
`C(2, 1) B(2, 2) / B(1, 1) = 1/3`. -/
example : (Nat.choose 2 1 : ℝ) * (beta (1 + ((1 : ℕ) : ℝ)) (1 + ((2 - 1 : ℕ) : ℝ)) / beta 1 1) =
    1 / 3 := by
  rw [choose_mul_beta_div_beta_eq_betaBinomialPMF one_pos one_pos]
  simp [betaBinomialPMF, ascPochhammer_succ_eval]
  norm_num

/-- Four successes in two trials have mass zero. -/
example : betaBinomialPMF 2 2 5 4 = 0 := by
  simp [betaBinomialPMF, Nat.choose_eq_zero_of_lt (by norm_num : 2 < 4)]

/-- `Var[Beta(1, 1)] = 1/12`, not the Bernoulli variance `1/4` of its mean `1/2`. -/
example : variance id (betaMeasure 1 1) = 1 / 12 ∧ variance id (betaMeasure 1 1) ≠ 1 / 4 := by
  rw [variance_id_betaMeasure one_pos one_pos]
  norm_num

/-- `Var[Beta(2, 3)] = 6 / (25 · 6) = 1/25`. -/
example : variance id (betaMeasure 2 3) = 1 / 25 := by
  rw [variance_id_betaMeasure (by norm_num) (by norm_num)]
  norm_num

end MathlibExtTest.Probability.Distributions.BetaVariance
