/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.CompressedPrecision
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix

-- Keep only the first coordinate. The second coordinate can have zero variance: the original
-- covariance is singular, but the retained precision is nonzero and ignores the second outcome.
example : compressedPrecision (!![1; 0] : Matrix (Fin 2) (Fin 1) ℚ) !![2, 0; 0, 0] =
    !![1/2, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [compressedPrecision, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv]
