/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LinearModel.WeightedLasso
import Mathlib.Tactic.NormNum

/-! # Tests for the coordinate-weighted lasso -/

open Matrix WeightedLasso

-- A nonzero residual and unequal coordinate penalties test both terms and their normalization.
example : loss (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 5] ![2, 3] ![-1, 2] = 29 / 2 := by
  norm_num [loss, Matrix.one_mulVec, Fin.sum_univ_two]

-- A rank-zero design has every coefficient as an exact unpenalized minimizer for zero response.
example (x : Fin 2 → ℝ) : IsMinOn (loss (0 : Matrix (Fin 1) (Fin 2) ℝ) 0 0) Set.univ x := by
  simpa only [Matrix.zero_mulVec] using
    (isMinOn_zero_iff (0 : Matrix (Fin 1) (Fin 2) ℝ) 0 x).mpr (by simp)
