/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ChiSquareMedian

/-! # The distribution function and the median of `χ²₁` -/

open ProbabilityTheory

/-- `P(χ²₁ ≤ 0) = 2 Φ(0) - 1 = 0`. -/
example : cdf (chiSquareMeasure 1) 0 = 0 := by
  rw [cdf_chiSquareMeasure_one le_rfl, Real.sqrt_zero, cdf_gaussianReal_zero]
  norm_num

/-- The distribution function vanishes below `0`. -/
example : cdf (chiSquareMeasure 1) (-1) = 0 :=
  cdf_chiSquareMeasure_one_of_neg (by norm_num)

/-- `(Φ⁻¹(3/4))²` is a median of `χ²₁`. -/
example : IsMedian (chiSquareMeasure 1) (cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2) :=
  isMedian_chiSquareMeasure_one_iff.2 rfl

/-- `0` is not a median of `χ²₁`, as `Φ⁻¹(3/4) > 0`. -/
example : ¬ IsMedian (chiSquareMeasure 1) 0 := by
  rw [isMedian_chiSquareMeasure_one_iff]
  exact (pow_pos (cdfQuantile_gaussianReal_pos ⟨by norm_num, by norm_num⟩) 2).ne

/-- The median of `χ²₁` is below `0.456`, the value Mägi and Morris (2010) divide by. -/
example : cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 < 0.456 :=
  cdfQuantile_three_quarters_sq_mem_Ioo.2.trans (by norm_num)

/-- The `1/2`-quantile of `χ²₄`, the reference law of a test with four degrees of freedom, is a
median of `χ²₄`. -/
example : IsMedian (chiSquareMeasure 4) (cdfQuantile (chiSquareMeasure 4) (1 / 2)) :=
  isMedian_chiSquareMeasure_cdfQuantile_half (by norm_num)

/-- With one degree of freedom the `1/2`-quantile is the unique median `(Φ⁻¹(3/4))²`. -/
example : cdfQuantile (chiSquareMeasure 1) (1 / 2) = cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 :=
  isMedian_chiSquareMeasure_one_iff.1 (isMedian_chiSquareMeasure_cdfQuantile_half one_pos)
