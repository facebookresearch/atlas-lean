/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Charpoly.PositiveEigenvalue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for positive eigenvalues of real matrices with negative determinant

* The swap matrix `!![0, 1; 1, 0]` has determinant `-1`, so it has a positive eigenvalue (it is
  `1`), also as a complex matrix.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.Charpoly.PositiveEigenvalue

example : ∃ μ : ℝ, 0 < μ ∧ μ ∈ spectrum ℝ !![(0 : ℝ), 1; 1, 0] :=
  _root_.Matrix.exists_pos_mem_spectrum_of_det_neg (by decide)
    (by simp [_root_.Matrix.det_fin_two])

example : ∃ μ ∈ spectrum ℂ ((!![(0 : ℝ), 1; 1, 0]).map (algebraMap ℝ ℂ)), 0 < μ.re :=
  _root_.Matrix.exists_re_pos_mem_spectrum_map_of_det_neg (by decide)
    (by simp [_root_.Matrix.det_fin_two])

end MathlibExtTest.LinearAlgebra.Matrix.Charpoly.PositiveEigenvalue
