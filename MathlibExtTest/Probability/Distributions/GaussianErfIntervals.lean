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
for `N(0, 1)` and `N(1, 4)` at their means (probability `1 / 2`), the open interval `(-1, 1)` for
`N(0, 1 / 2)` (probability `erf 1`), and a set that differs from `(-∞, 0)` by the point `1` has
probability `1 / 2` under `N(0, 1)`.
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

/-- Adding the point `1` to `(-∞, 0)` does not change its probability under `N(0, 1)`. -/
example : (gaussianReal 0 1).real (Iio 0 ∪ {1}) = 1 / 2 := by
  rw [gaussianReal_real_congr_of_countable 0 one_ne_zero (countable_singleton 1)
    (t := Iio 0) fun x hx => by simp only [mem_singleton_iff] at hx; simp [hx],
    gaussianReal_real_Iio_eq_erf 0 0 one_ne_zero]
  simp [erf_zero]

end MathlibExtTest.Probability.Distributions.GaussianErfIntervals
