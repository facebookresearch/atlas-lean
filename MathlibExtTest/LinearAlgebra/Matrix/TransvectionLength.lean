/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.TransvectionLength
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases

/-!
# Tests for the transvection count of Gauss's pivot algorithm

Over `𝔽₂`, the coordinate swap of `𝔽₂²` is a product of three transvections (three controlled-NOT
gates), and the count gives at most `2² = 4` for it. The zero matrix is no product of
transvections, so the hypothesis `det M ≠ 0` cannot be dropped. Over `ℚ`, `diag(2, 1)` is no
product of transvections, as its determinant is `2`, so the diagonal factor of the general
factorization cannot be dropped either; the count still gives it the form `L * D * L'`.
-/

open Matrix Matrix.TransvectionStruct
open MathlibExt.LinearAlgebra.Matrix.TransvectionLength

namespace MathlibExtTest.LinearAlgebra.Matrix.TransvectionLength

/-- The coordinate swap of `𝔽₂²`. -/
private def swapMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]

-- The swap is three controlled-NOT gates, computed entry by entry.
example : swapMatrix = (([⟨0, 1, by decide, 1⟩, ⟨1, 0, by decide, 1⟩, ⟨0, 1, by decide, 1⟩] :
    List (TransvectionStruct (Fin 2) (ZMod 2))).map toMatrix).prod := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

-- The count applies, as `det swapMatrix = -1 = 1` in `𝔽₂`.
example : ∃ L : List (TransvectionStruct (Fin 2) (ZMod 2)),
    swapMatrix = (L.map toMatrix).prod ∧ L.length ≤ 4 := by
  have hdet : swapMatrix.det ≠ 0 := by
    rw [swapMatrix, det_fin_two_of]
    decide
  simpa using exists_list_transvec_prod_eq_length_le_of_det_ne_zero swapMatrix hdet

-- `det M ≠ 0` cannot be dropped: a product of transvections has determinant `1`.
example : ¬ ∃ L : List (TransvectionStruct (Fin 2) (ZMod 2)),
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = (L.map toMatrix).prod := by
  rintro ⟨L, hL⟩
  have h := congrArg det hL
  rw [det_toMatrix_prod, det_zero] at h
  exact zero_ne_one h

-- Over `ℚ` the diagonal factor cannot be dropped: `det (diag(2, 1)) = 2 ≠ 1`.
example : ¬ ∃ L : List (TransvectionStruct (Fin 2) ℚ),
    diagonal ![2, 1] = (L.map toMatrix).prod := by
  rintro ⟨L, hL⟩
  have h := congrArg det hL
  rw [det_toMatrix_prod, det_diagonal, Fin.prod_univ_two] at h
  norm_num at h

-- The count still writes `diag(2, 1)` as `L * D * L'`, with at most `2² = 4` transvections.
example : ∃ (L L' : List (TransvectionStruct (Fin 2) ℚ)) (D : Fin 2 → ℚ),
    diagonal ![2, 1] = (L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod ∧
      L.length + L'.length ≤ 4 := by
  simpa using exists_list_transvec_mul_diagonal_mul_list_transvec_length_le
    (diagonal ![(2 : ℚ), 1])

end MathlibExtTest.LinearAlgebra.Matrix.TransvectionLength
