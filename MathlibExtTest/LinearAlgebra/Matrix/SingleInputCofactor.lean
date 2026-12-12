/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SingleInputCofactor
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of the input-row/output-column convention -/

open Matrix

-- A nonsymmetric matrix and odd row-plus-column parity: transposing would give -3, not -5.
example : (-(1 : ℤ)) * (-5) = ((-1 : ℤ) ^ (0 + 1) *
    ((!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (0 : Fin 2).succAbove (1 : Fin 2).succAbove).det) * (-1) := by
  have h : (!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![7, -5] =
      Pi.single 0 (-1) := by
    ext k; fin_cases k <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
  simpa [Matrix.det_fin_two] using Matrix.det_mul_apply_of_mulVec_eq_single (1 : Fin 2) h

-- Closing an off-diagonal path adds the edge from the omitted column to the omitted row.
example : Matrix.completeMinorPerm (0 : Fin 3) 2 1 2 = 0 ∧
    Matrix.completeMinorPerm (0 : Fin 3) 2 1 0 = 1 := by decide

-- For one node the input and output coincide; the empty minor has determinant one.
example (A : Matrix (Fin 1) (Fin 1) ℤ) :
    (A.submatrix (0 : Fin 1).succAbove (0 : Fin 1).succAbove).det = 1 := Matrix.det_isEmpty
