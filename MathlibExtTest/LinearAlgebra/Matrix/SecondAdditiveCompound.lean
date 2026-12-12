/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SecondAdditiveCompound
import Mathlib.Tactic.NormNum

/-! # Tests for the second additive compound of a `3 × 3` matrix -/

open Matrix Polynomial

-- An asymmetric matrix pins the two negative entries and the row/column convention.
example : secondAdditiveCompound (!![1, 2, 3; 4, 5, 6; 7, 8, 9] : Matrix (Fin 3) (Fin 3) ℤ) =
    !![6, 6, -3; 8, 10, 2; -7, 4, 14] :=
  (secondAdditiveCompound_eq _).trans (by rfl)

-- A non-diagonal matrix with a repeated eigenvalue: the repeated pairwise sum is retained.
example : (secondAdditiveCompound
    (!![1, 7, 2; 0, 1, 3; 0, 0, 4] : Matrix (Fin 3) (Fin 3) ℚ)).charpoly =
    (X - C 2) * (X - C 5) ^ 2 := by
  rw [charpoly_secondAdditiveCompound]
  have hM : (!![1, 7, 2; 0, 1, 3; 0, 0, 4] : Matrix (Fin 3) (Fin 3) ℚ).charpoly =
      (X - C 1) ^ 2 * (X - C 4) := by
    rw [charpoly_fin_three]
    norm_num [det_fin_three, trace_fin_three, Matrix.cons_val', Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Polynomial.C_ofNat]
    ring
  rw [hM]
  norm_num [trace_fin_three, Matrix.cons_val', Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    mul_comp, pow_comp, sub_comp, Polynomial.C_ofNat]
  ring

-- Trace and determinant can be negative while the second compound determinant is positive.
example : ¬ (!![-5, 0, 0; 0, 1, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  rw [isHurwitz_iff_trace_det_secondAdditiveCompound_neg, secondAdditiveCompound_eq]
  norm_num [det_fin_three, trace_fin_three, Matrix.cons_val', Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]
