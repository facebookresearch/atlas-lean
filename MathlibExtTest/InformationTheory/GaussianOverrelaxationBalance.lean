/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianOverrelaxationBalance

open InformationTheory ProbabilityTheory MeasureTheory Real
open scoped NNReal

-- A negative coefficient and a nonunit variance give innovation variance three.
example (y : ℝ) :
    (∫ x, gaussianPDFReal 0 4 x * gaussianPDFReal (-(x / 2)) 3 y) = gaussianPDFReal 0 4 y := by
  have h := (gaussian_overrelaxation_balance 0 (-(1/2)) (4 : ℝ≥0)
    (by norm_num) (by norm_num) (by norm_num)).2 y
  norm_num at h
  have hv : (4 : ℝ≥0) * Real.toNNReal (3 / 4) = 3 := by
    ext; norm_num [Real.toNNReal_of_nonneg]
  rw [hv] at h
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using h
