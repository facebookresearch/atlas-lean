/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianTwoSigma

@[expose] public section

/-!
# Tests for the two-sigma rule for the normal distribution

The module adds no definitions. The examples instantiate the bounds at the mean `3` and the
variance `4` (standard deviation `2`), where the two-sigma interval is `(-1, 7)`, and at the
standard normal law.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace MathlibExtTest.Probability.Distributions.GaussianTwoSigma

/-- **Square root of the test variance.** The standard deviation of the variance `4` is `2`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem sqrt_four : √((4 : ℝ≥0) : ℝ) = 2 := by
  rw [show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- For `N(3, 4)` the interval `(-1, 7)` has probability strictly between `19/20` and `24/25`. -/
example : 19 / 20 < (gaussianReal 3 4).real (Ioo (-1) 7) ∧
    (gaussianReal 3 4).real (Ioo (-1) 7) < 24 / 25 := by
  have h1 := gaussianReal_Ioo_two_sigma_gt 3 (v := 4) (by norm_num)
  have h2 := gaussianReal_Ioo_two_sigma_lt 3 4
  rw [sqrt_four] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- The two-sigma probability of `N(3, 4)` is not `1`: some mass lies outside `(-1, 7)`. -/
example : (gaussianReal 3 4).real (Ioo (-1) 7) ≠ 1 := by
  have h2 := gaussianReal_Ioo_two_sigma_lt 3 4
  rw [sqrt_four] at h2
  norm_num at h2
  exact (h2.trans (by norm_num : (24 / 25 : ℝ) < 1)).ne

/-- The closed interval `[-1, 7]` also has probability greater than `19/20` under `N(3, 4)`. -/
example : 19 / 20 < (gaussianReal 3 4).real (Icc (-1) 7) := by
  have h := gaussianReal_Icc_two_sigma_gt 3 (v := 4) (by norm_num)
  rw [sqrt_four] at h
  norm_num at h
  exact h

/-- A cap `2 √4 = 4 ≤ 5` gives probability greater than `19/20` to `(-2, 8)` under `N(3, 4)`. -/
example : 19 / 20 < (gaussianReal 3 4).real (Ioo (-2) 8) := by
  have h := gaussianReal_Ioo_gt_of_two_sqrt_le 3 (v := 4) (by norm_num) (t := 5)
    (by rw [sqrt_four]; norm_num)
  norm_num at h
  exact h

/-- For the standard normal law, `(-2, 2)` has probability between `19/20` and `24/25`. -/
example : 19 / 20 < (gaussianReal 0 1).real (Ioo (-2) 2) ∧
    (gaussianReal 0 1).real (Ioo (-2) 2) < 24 / 25 := by
  have h1 := gaussianReal_Ioo_two_sigma_gt 0 (v := 1) one_ne_zero
  have h2 := gaussianReal_Ioo_two_sigma_lt 0 1
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- With variance `0` the law is the point mass at the mean, so the open two-sigma interval is
empty and has probability `0 < 24/25`. -/
example : (gaussianReal 3 0).real (Ioo (3 - 2 * √((0 : ℝ≥0) : ℝ)) (3 + 2 * √((0 : ℝ≥0) : ℝ))) =
    0 := by
  simp

end MathlibExtTest.Probability.Distributions.GaussianTwoSigma
