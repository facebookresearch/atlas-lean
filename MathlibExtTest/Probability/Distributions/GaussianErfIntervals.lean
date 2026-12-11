/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianErfIntervals

/-!
# Tests for Gaussian probabilities of open half-lines and intervals

The error function tends to `-1` along `x ↦ -x` as `x → ∞`. The open half-lines are evaluated
for `N(0, 1)` and `N(1, 4)` at their means (probability `1 / 2`) and for `N(0, 1 / 2)` off the
mean, where `√(2v) = 1`: `(-∞, 1)` has probability `(1 + erf 1) / 2` and `(1, ∞)` probability
`(1 - erf 1) / 2`, which differ since `erf 1 > 0`. The open interval `(-1, 1)` has probability
`erf 1` under `N(0, 1 / 2)`, and `(0, 1)` has probability `erf 1 / 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal

namespace MathlibExtTest.Probability.Distributions.GaussianErfIntervals

example : Tendsto (fun x => erf (-x)) atTop (𝓝 (-1)) :=
  tendsto_erf_atBot.comp tendsto_neg_atTop_atBot

example : (gaussianReal 0 1).real (Iio 0) = 1 / 2 := by
  rw [gaussianReal_real_Iio_eq_erf 0 0 one_ne_zero]
  simp [erf_zero]

example : (gaussianReal 1 4).real (Ioi 1) = 1 / 2 := by
  rw [gaussianReal_real_Ioi_eq_erf 1 1 (by norm_num)]
  simp [erf_zero]

/-- Under `N(0, 1 / 2)`, `√(2 v) = 1`, so the interval `(-1, 1)` has probability
`(erf 1 - erf (-1)) / 2 = erf 1`. -/
example : (gaussianReal 0 (1 / 2)).real (Ioo (-1) 1) = erf 1 := by
  rw [gaussianReal_real_Ioo_eq_erf 0 (by norm_num) (by norm_num : (-1 : ℝ) ≤ 1)]
  have h : √(2 * (((1 / 2 : ℝ≥0)) : ℝ)) = 1 := by norm_num
  rw [h, show (-1 : ℝ) - 0 = -1 by ring, show (1 : ℝ) - 0 = 1 by ring, div_one, div_one, erf_neg]
  ring

private theorem sqrt_two_mul_half : √(2 * (((1 / 2 : ℝ≥0)) : ℝ)) = 1 := by norm_num

/-- Off the mean: under `N(0, 1 / 2)` the half-line `(-∞, 1)` has probability `(1 + erf 1) / 2`. -/
example : (gaussianReal 0 (1 / 2)).real (Iio 1) = (1 + erf 1) / 2 := by
  rw [gaussianReal_real_Iio_eq_erf 0 1 (by norm_num), sqrt_two_mul_half, sub_zero, div_one]

/-- Off the mean: under `N(0, 1 / 2)` the half-line `(1, ∞)` has probability `(1 - erf 1) / 2`. -/
example : (gaussianReal 0 (1 / 2)).real (Ioi 1) = (1 - erf 1) / 2 := by
  rw [gaussianReal_real_Ioi_eq_erf 0 1 (by norm_num), sqrt_two_mul_half, sub_zero, div_one]

/-- The two half-lines beyond `1` have different probabilities, as `erf 1 > 0`. -/
example : (gaussianReal 0 (1 / 2)).real (Ioi 1) < (gaussianReal 0 (1 / 2)).real (Iio 1) := by
  rw [gaussianReal_real_Iio_eq_erf 0 1 (by norm_num), gaussianReal_real_Ioi_eq_erf 0 1
    (by norm_num), sqrt_two_mul_half, sub_zero, div_one]
  have := erf_pos_of_pos (one_pos : (0 : ℝ) < 1)
  linarith

/-- Under `N(0, 1 / 2)` the interval `(0, 1)` has probability `erf 1 / 2`. -/
example : (gaussianReal 0 (1 / 2)).real (Ioo 0 1) = erf 1 / 2 := by
  rw [gaussianReal_real_Ioo_eq_erf 0 (by norm_num) (by norm_num : (0 : ℝ) ≤ 1),
    sqrt_two_mul_half, sub_zero, sub_zero, div_one, zero_div, erf_zero, sub_zero]

end MathlibExtTest.Probability.Distributions.GaussianErfIntervals
