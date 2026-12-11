/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BHVFrechetConfidenceSets
import Mathlib.Tactic

open BHVFrechetConfidence

-- A lower total variance need not imply larger coverage of an anisotropic ellipsoid.
example : transformedCov.trace < logCov.trace := by
  norm_num [Matrix.trace, transformedCov, adjustment, Matrix.mul_apply, logCov_eq, Fin.sum_univ_two]

example : logCov.det ≠ 0 := by rw [logCov_det]; norm_num

-- Choosing only the rare tree puts the fit at that tree, without any covariance adjustment.
example : fitted ![0, 1, 0] = coords false (tree 1) := by
  simp [fitted]

-- The first chart has both internal edges; the opposite tree has neither.
example : coords false (tree 2) = 0 := by
  ext i
  fin_cases i <;> norm_num [coords, tree, onOrthant, edge]
