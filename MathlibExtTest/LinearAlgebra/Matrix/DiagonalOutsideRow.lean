/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DiagonalOutsideRow
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for matrices that are diagonal outside one row

* `M = [[-1, 5, 7], [0, -2, 0], [0, 0, -3]]` (diagonal outside row `0`) has determinant
  `(-1)(-2)(-3) = -6`, which the cofactor formula `Matrix.det_fin_three` confirms, and it is
  Hurwitz.
* `N = [[2, 0, 0], [4, -1, 6], [0, 0, 3]]` (diagonal outside row `1`) has characteristic
  polynomial `(X - 2)(X + 1)(X - 3)`, and it is not Hurwitz.
* `P = [[-1, 5, 7], [0, 2, 0], [0, 0, -3]]` has complex eigenvalues `-1`, `2` and `-3`, so it is
  not Hurwitz although its other two diagonal entries are negative.
* The shape matters: `[[0, 1], [-1, 0]]` is diagonal outside no row; its diagonal entries are
  `0, 0`, but its characteristic polynomial is `X² + 1`, so `i` is an eigenvalue.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.DiagonalOutsideRow

open _root_.Matrix Polynomial

private def M : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 5, 7; 0, -2, 0; 0, 0, -3]

private def N : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 4, -1, 6; 0, 0, 3]

private def P : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 5, 7; 0, 2, 0; 0, 0, -3]

private theorem M_offDiag : ∀ k, k ≠ 0 → ∀ l, l ≠ k → M k l = 0 := by
  intro k hk l hl
  fin_cases k <;> fin_cases l <;> simp_all [M]

private theorem N_offDiag : ∀ k, k ≠ 1 → ∀ l, l ≠ k → N k l = 0 := by
  intro k hk l hl
  fin_cases k <;> fin_cases l <;> simp_all [N]

private theorem P_offDiag : ∀ k, k ≠ 0 → ∀ l, l ≠ k → P k l = 0 := by
  intro k hk l hl
  fin_cases k <;> fin_cases l <;> simp_all [P]

-- `det M = (-1) (-2) (-3) = -6`.
example : M.det = -6 := by
  rw [det_eq_prod_diag_of_offDiag_eq_zero 0 M_offDiag]
  simp [M, Fin.prod_univ_three]
  norm_num

-- The cofactor expansion gives the same value `-6`.
example : M.det = -6 := by
  rw [det_fin_three]
  simp [M]
  norm_num

-- `charpoly N = (X - 2) (X + 1) (X - 3)`.
example : N.charpoly = (X - C 2) * (X - C (-1)) * (X - C 3) := by
  rw [charpoly_eq_prod_of_offDiag_eq_zero 1 N_offDiag]
  simp [N, Fin.prod_univ_three]

-- The diagonal of `M` is `-1, -2, -3`, all negative, so `M` is Hurwitz.
example : M.IsHurwitz := by
  rw [isHurwitz_iff_of_offDiag_eq_zero 0 M_offDiag]
  intro k
  fin_cases k <;> norm_num [M]

-- `N` has the positive diagonal entries `2` and `3`, so it is not Hurwitz.
example : ¬ N.IsHurwitz := by
  rw [isHurwitz_iff_of_offDiag_eq_zero 1 N_offDiag]
  intro h
  have := h 0
  norm_num [N] at this

-- The complex eigenvalues of `P` are `-1`, `2` and `-3`.
example : spectrum ℂ (P.map (algebraMap ℝ ℂ)) = {-1, 2, -3} := by
  rw [spectrum_map_eq_range_diag_of_offDiag_eq_zero 0 P_offDiag]
  ext μ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k <;> norm_num [P]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num [P]⟩
    · exact ⟨1, by norm_num [P]⟩
    · exact ⟨2, by norm_num [P]⟩

-- So `P` is not Hurwitz: its eigenvalue `2` has positive real part.
example : ¬ P.IsHurwitz := by
  rw [isHurwitz_iff_of_offDiag_eq_zero 0 P_offDiag]
  intro h
  have := h 1
  norm_num [P] at this

-- Without the shape the eigenvalues need not be diagonal entries: `[[0, 1], [-1, 0]]` has
-- diagonal entries `0, 0`, trace `0` and determinant `1`, so `i` is an eigenvalue.
example : Complex.I ∈
    spectrum ℂ ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two, trace_fin_two, det_fin_two]
  simp

end MathlibExtTest.LinearAlgebra.Matrix.DiagonalOutsideRow
