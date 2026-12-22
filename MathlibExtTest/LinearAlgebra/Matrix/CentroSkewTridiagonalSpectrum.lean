/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CentroSkewTridiagonalSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small orders of the unscaled centro-skew tridiagonal matrix

Compute the characteristic polynomials from the entries, independently of the cosine formula.
In order three the nonzero eigenvalues are `±i`; in order four the double zero is defective.
A positive row scaling in order three illustrates why the signs alone do not settle nilpotence.
-/

open Matrix Polynomial

namespace Matrix.CentroSkew.Examples

private lemma entries_two : tridiagonal 2 = !![-1, 1; -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tridiagonal, Matrix.of_apply]

private lemma entries_three : tridiagonal 3 = !![-1, 1, 0; -1, 0, 1; 0, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tridiagonal, Matrix.of_apply]

private lemma entries_four : tridiagonal 4 =
    !![-1, 1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1; 0, 0, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tridiagonal, Matrix.of_apply]

private lemma ne_zero_two : tridiagonal 2 ≠ 0 := by
  intro h
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 1) h
  norm_num [entries_two] at this

private lemma sq_two : tridiagonal 2 ^ 2 = 0 := by
  rw [entries_two, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isNilpotent_two : IsNilpotent (tridiagonal 2) := ⟨2, sq_two⟩

private lemma rank_two : (tridiagonal 2).rank = 1 := by
  have hupper := Matrix.rank_add_rank_le_card_of_mul_eq_zero (pow_two (tridiagonal 2) ▸ sq_two)
  let r : Fin 1 → Fin 2 := fun _ ↦ 0
  let c : Fin 1 → Fin 2 := fun _ ↦ 1
  have hminor : ((tridiagonal 2).submatrix r c).det ≠ 0 := by
    norm_num [Matrix.det_unique, Matrix.submatrix_apply, r, c, entries_two]
  have hlower := Matrix.rank_submatrix_le (tridiagonal 2) r c
  rw [Matrix.rank_of_det_ne_zero hminor] at hlower
  simp only [Fintype.card_fin] at hlower hupper
  omega

private lemma charpoly_two : (tridiagonal 2).charpoly = X ^ 2 := by
  rw [entries_two, Matrix.charpoly, Matrix.det_fin_two]
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  ring

private lemma charpoly_three : (tridiagonal 3).charpoly = X * (X ^ 2 + 1) := by
  rw [entries_three, Matrix.charpoly, Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  ring

private lemma charpoly_four : (tridiagonal 4).charpoly = X ^ 2 * (X ^ 2 + 2) := by
  rw [entries_four, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Matrix.charmatrix_apply, Matrix.diagonal_apply]
  ring

/-- Compare the public cosine product and its index range with the direct determinant. -/
private lemma cosineProduct_three :
    X * (∏ j : Fin 2, (X - C (2 * Complex.I *
      (Real.cos (((j.val : ℝ) + 1) * Real.pi / 3) : ℂ)))) = X * (X ^ 2 + 1) :=
  (charpoly_tridiagonal 3 (by decide)).symm.trans charpoly_three

private lemma eigenvalues_three (z : ℂ) :
    Module.End.HasEigenvalue (tridiagonal 3).mulVecLin z ↔
      z = 0 ∨ z = Complex.I ∨ z = -Complex.I := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin, charpoly_three]
  simp only [Polynomial.IsRoot, eval_mul, eval_X, eval_add, eval_pow, eval_one, mul_eq_zero]
  rw [← sq_eq_sq_iff_eq_or_eq_neg, Complex.I_sq, eq_neg_iff_add_eq_zero]

private lemma not_isNilpotent_three : ¬IsNilpotent (tridiagonal 3) := by
  intro h
  have heq := isNilpotent_iff_eq_zero.mp
    ((tridiagonal 3).isNilpotent_charpoly_sub_pow_of_isNilpotent h)
  have heval := congrArg (Polynomial.eval (1 : ℂ)) heq
  norm_num [charpoly_three] at heval

/-- Doubling just the end rows preserves all entry signs, but makes the cube zero. -/
private lemma scaled_nilpotent_three :
    (diagonal (![2, 1, 2] : Fin 3 → ℂ) * tridiagonal 3) ^ 3 = 0 := by
  rw [entries_three, pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]

private lemma eigenbasis_three :
    ∃ (b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ)) (d : Fin 3 → ℂ),
      ∀ j, tridiagonal 3 *ᵥ b j = d j • b j :=
  (tridiagonal_eigenbasis_iff_odd 3 (by decide)).2 ⟨1, rfl⟩

/-- A Jordan chain of length two; the middle vector really is nonzero. -/
private lemma zeroChain_four :
    tridiagonal 4 *ᵥ ![0, 1, 1, 2] = (fun _ ↦ 1) ∧
    (fun _ : Fin 4 ↦ (1 : ℂ)) ≠ 0 ∧ tridiagonal 4 *ᵥ (fun _ ↦ 1) = 0 := by
  rw [entries_four]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four]
  · exact fun h ↦ one_ne_zero (congrFun h 0)
  · funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four]

private lemma not_eigenbasis_four :
    ¬∃ (b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ)) (d : Fin 4 → ℂ),
      ∀ j, tridiagonal 4 *ᵥ b j = d j • b j := by
  rw [tridiagonal_eigenbasis_iff_odd 4 (by decide)]
  decide

end Matrix.CentroSkew.Examples
