/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianContrast

/-! # Gaussian contrasts with unequal signed weights and a nonzero offset -/

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.GaussianContrast

/-- Weights `2,-1` and offset `3` give mean `3` and variance `5`, not `1` or `3`. -/
public theorem weighted_difference :
    HasLaw (fun z : Fin 2 → ℝ => 3 + (2 * z 0 - z 1)) (gaussianReal 3 5)
      (Measure.pi fun _ => gaussianReal 0 1) := by
  have h := hasLaw_affine_normal ![2, -1] 3
  have hv : (∑ i : Fin 2, NNReal.mk ((![2, -1] i : ℝ) ^ 2) (sq_nonneg _)) = 5 := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    norm_num [Fin.sum_univ_succ, NNReal.coe_mk]
  rw [hv] at h
  simpa [Fin.sum_univ_succ, sub_eq_add_neg] using h

end MathlibExtTest.Probability.Distributions.GaussianContrast
