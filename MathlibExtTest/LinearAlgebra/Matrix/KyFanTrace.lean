/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KyFanTrace

/-! # Endpoint tests for Ky Fan's trace maximum principle -/

open Matrix

variable {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}

-- The empty frame attains zero even for a nonempty, indefinite matrix.
private theorem empty_frame_maximum (hQ : Q.IsHermitian) :
    IsGreatest {z : ℝ | ∃ U : Matrix (Fin p) (Fin 0) ℝ, Uᵀ * U = 1 ∧ (Uᵀ * Q * U).trace = z}
      0 := by
  simpa using hQ.isGreatest_trace (Nat.zero_le p)

-- With every column retained, the sum in the attainment theorem is exactly the original trace.
private theorem full_trace (hQ : Q.IsHermitian) :
    (∑ j : Fin p, (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues
      finrank_euclideanSpace_fin j) = Q.trace := by
  have h := hQ.trace_leadingFrame (le_refl p)
  rw [trace_mul_cycle, mul_eq_one_comm.mp (hQ.leadingFrame_orthonormal (le_refl p)), one_mul] at h
  exact h.symm

-- The variational bound is valid without positivity, including at a negative definite matrix.
private theorem negative_definite_bound {U : Matrix (Fin 2) (Fin 1) ℝ} (hU : Uᵀ * U = 1) :
    (Uᵀ * (-1 : Matrix (Fin 2) (Fin 2) ℝ) * U).trace ≤
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_one.neg (n := Fin 2) (α := ℝ))).eigenvalues
        finrank_euclideanSpace_fin 0 := by
  simpa [Fin.sum_univ_one] using
    (isHermitian_one (n := Fin 2) (α := ℝ)).neg.trace_le_sum_eigenvalues (by decide : 1 ≤ 2) hU
