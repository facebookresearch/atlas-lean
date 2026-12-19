/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.GaussianWaldCoverage
import Mathlib.Tactic

open ProbabilityTheory Matrix
open scoped Matrix

-- The coordinate bound is tight on the line d x = b y, including non-diagonal covariance.
example : GaussianWald.statistic !![(2 : ℝ), 1; 1, 1] ![3, 3] = 9 := by
  norm_num [GaussianWald.statistic, Matrix.inv_def, Matrix.det_fin_two_of,
    Matrix.adjugate_fin_two_of, Ring.inverse_eq_inv, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

-- A singular zero precision contributes zero for every input under the totalized inverse.
example : GaussianWald.statistic (0 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 3] = 0 := by
  simp [GaussianWald.statistic]

-- Nondiagonal covariance: whitening after a shear recovers the sum of squares.
example : GaussianWald.statistic (!![(1 : ℝ), 1; 0, 1] * !![1, 0; 1, 1])
    (!![1, 1; 0, 1] *ᵥ ![1, -2]) = 5 := by
  have h := GaussianWald.statistic_covariance_factor !![(1 : ℝ), 1; 0, 1]
    (by norm_num [Matrix.det_fin_two_of]) ![1, -2]
  change GaussianWald.statistic (!![(1 : ℝ), 1; 0, 1] * !![(1 : ℝ), 1; 0, 1].transpose) _ = 5
  convert h using 1; norm_num [Fin.sum_univ_two]
