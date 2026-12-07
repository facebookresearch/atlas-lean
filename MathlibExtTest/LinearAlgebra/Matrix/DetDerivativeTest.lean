/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DetDerivative

open Matrix Polynomial

private noncomputable def A : Matrix (Fin 2) (Fin 2) ℤ[X] := !![X, X ^ 2; 1, X ^ 2]

-- The sum of replaced-row determinants gives a nonconstant polynomial.
private theorem derivative_det_explicit_from_rows : derivative A.det = 3 * X ^ 2 - 2 * X := by
  rw [derivative_det_eq_sum_det_updateRow, Fin.sum_univ_two]
  simp [A, det_fin_two, updateRow_apply, derivative_pow]
  ring

-- The adjugate formula yields the same derivative on the same nonsymmetric matrix.
private theorem derivative_det_explicit_from_adjugate : derivative A.det = 3 * X ^ 2 - 2 * X := by
  rw [derivative_det_eq_trace_adjugate_mul, trace_fin_two]
  simp [A, adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two, derivative_pow]
  ring

private theorem derivative_det_empty : derivative (0 : Matrix (Fin 0) (Fin 0) ℤ[X]).det = 0 := by
  exact (derivative_det_eq_sum_det_updateRow (0 : Matrix (Fin 0) (Fin 0) ℤ[X])).trans
    (Finset.sum_eq_zero fun i _ => Fin.elim0 i)
