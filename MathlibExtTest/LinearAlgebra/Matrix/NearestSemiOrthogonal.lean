/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

namespace MathlibExtTest.LinearAlgebra.Matrix.NearestSemiOrthogonal

private def row : Matrix (Fin 1) (Fin 2) ℝ := !![2, 0]
private def unitRow : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
private def rowWeights : Fin 2 → ℝ := ![2, 0]

private theorem row_svd : row = (1 : Matrix (Fin 1) (Fin 1) ℝ) *
    (of fun (i : Fin 1) (j : Fin 2) => if i.val = j.val then rowWeights j else 0) *
    (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [row, rowWeights, of_apply, cons_val_succ]

private theorem row_gram : row * rowᵀ = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [row, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, cons_val_succ]

private theorem row_rank : row.rank = min 1 2 := by
  have hN : (4 : ℝ) ≠ 0 := by norm_num
  rw [← rank_self_mul_transpose row, row_gram,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hN),
    rank_one, Fintype.card_fin]
  decide

private theorem unitRow_nearest : row.IsNearestSemiOrthogonal unitRow := by
  have hpos (j : Fin 2) : 0 ≤ rowWeights j := by
    fin_cases j <;> norm_num [rowWeights, cons_val_succ]
  have htail (j : Fin 2) (hj : 1 ≤ j.val) : rowWeights j = 0 := by
    fin_cases j <;> norm_num [rowWeights, cons_val_succ] at *
  have h := isNearestSemiOrthogonal_of_svd (one_mem _) (one_mem _) hpos htail row_svd
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  convert h using 1
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [unitRow, of_apply, cons_val_succ]

/-- The unit row is the unique nearest matrix to `[2, 0]`; its entries are identified with the
canonical polar factor, and the squared error is one. -/
example : row.polarFactor = unitRow ∧ (∃! A, row.IsNearestSemiOrthogonal A) ∧
    ‖unitRow - row‖ ^ (2 : ℕ) = 1 := by
  refine ⟨((isNearestSemiOrthogonal_iff_eq_polarFactor_of_fullRank row unitRow row_rank).mp
    unitRow_nearest).symm, (existsUnique_isNearestSemiOrthogonal_iff row).mpr row_rank, ?_⟩
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have h : (∑ i : Fin 1, ∑ j : Fin 2, ‖(unitRow - row) i j‖ ^ (2 : ℝ)) = 1 := by
    norm_num [Fin.sum_univ_one, Fin.sum_univ_two, unitRow, row, Matrix.sub_apply,
      Real.rpow_two, Real.norm_eq_abs, cons_val_succ]
  rw [h, Real.sqrt_one, one_pow]

private theorem unitRow_semiOrthogonal : unitRow.IsSemiOrthogonal := by
  apply (isSemiOrthogonal_iff _).mpr
  left
  ext i j
  fin_cases i
  fin_cases j
  norm_num [unitRow, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, cons_val_succ]

/-- A rectangular `1 × 2` semi-orthogonal matrix need not have orthonormal columns.
Its Frobenius norm squared is one, not the number of columns. -/
example : ‖unitRow‖ ^ (2 : ℕ) = 1 ∧ |unitRow 0 0| = 1 ∧ |unitRow 0 1| = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := unitRow_semiOrthogonal.frobenius_sq_eq_min
    norm_num at h ⊢
    exact h
  · norm_num [unitRow, cons_val_succ]
  · norm_num [unitRow, cons_val_succ]

private def d : Fin 2 → ℝ := ![3, 0]
private def target : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
private def flipped : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![(1 : ℝ), -1])

private theorem deficient_svd : target = (1 : Matrix (Fin 2) (Fin 2) ℝ) *
    (of fun (i : Fin 2) (j : Fin 2) => if i.val = j.val then d j else 0) *
    (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  by_cases h : i = j
  · subst j
    simp [target, of_apply]
  · simp [target, of_apply, h, Fin.val_ne_of_ne h]

/-- Changing only the sign at the zero singular value gives two distinct minimizers for
`diag(3, 0)`, whereas changing the sign at the positive singular value does not. -/
example : target.IsNearestSemiOrthogonal (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    target.IsNearestSemiOrthogonal flipped ∧ flipped ≠ 1 ∧
    ¬target.IsNearestSemiOrthogonal (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hd (j : Fin 2) : 0 ≤ d j := by
    fin_cases j <;> norm_num [d, cons_val_succ]
  have hz (j : Fin 2) (hj : 2 ≤ j.val) : d j = 0 := (Nat.not_le_of_lt j.isLt hj).elim
  have hf : flipped.IsSemiOrthogonal := by
    apply (isSemiOrthogonal_iff _).mpr
    left
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [flipped, Matrix.mul_apply, transpose_apply,
      diagonal_apply, one_apply, Fin.sum_univ_two, cons_val_succ]
  have hm : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSemiOrthogonal := by
    apply (isSemiOrthogonal_iff _).mpr
    exact Or.inl (by simp)
  have h := isNearestSemiOrthogonal_of_svd (one_mem _) (one_mem _) hd hz deficient_svd
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  have hunit : (of fun i j : Fin 2 => if i.val = j.val then (1 : ℝ) else 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [of_apply, one_apply]
  refine ⟨hunit ▸ h, ?_, ?_, ?_⟩
  · apply (isNearestSemiOrthogonal_iff_of_svd (one_mem _) (one_mem _) hd hz deficient_svd hf).mpr
    intro j hj hpos
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
    fin_cases j <;> norm_num [flipped, d, diagonal_apply, cons_val_succ] at *
  · intro e
    have he := congrFun (congrFun e (1 : Fin 2)) (1 : Fin 2)
    norm_num [flipped, diagonal_apply, cons_val_succ] at he
  · intro hnear
    have he := (isNearestSemiOrthogonal_iff_of_svd (one_mem _) (one_mem _) hd hz
      deficient_svd hm).mp hnear 0 (by decide) (by norm_num [d])
    norm_num at he

end MathlibExtTest.LinearAlgebra.Matrix.NearestSemiOrthogonal
