/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HurwitzBlockTriangular
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

-- The upper left block `!![-1, 1; -1, -1]` has trace `-2` and determinant `2`, and the last
-- diagonal entry is `-2`, so the matrix is Hurwitz whatever its last row.
example : (!![-1, 1, 0; -1, -1, 0; 3, 4, -2] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz :=
  Matrix.isHurwitz_of_col_two_eq_zero _ (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
