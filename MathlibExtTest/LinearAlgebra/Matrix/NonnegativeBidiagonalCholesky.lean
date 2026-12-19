/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.NonnegativeBidiagonalCholesky
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Nonnegative lower bidiagonal Cholesky factors

The first two examples have, respectively, two nonzero adjacent edges and one zero
edge. The last matrix has a nonzero corner. Although it is entrywise nonnegative
and positive definite, its unique positive-diagonal lower triangular Cholesky
factor has a negative entry. This rules out only factors of that triangular form.
-/

open Matrix

namespace BidiagExamples

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def Tridiagonal (A : Mat) : Prop :=
  ∀ i j : Fin 3, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0

private def LowerBidiagonal (L : Mat) : Prop :=
  L.IsLowerTriangular ∧ ∀ i j : Fin 3, j.val + 1 < i.val → L i j = 0

private lemma gram_posDef {A L : Mat} (hL : L.IsLowerTriangular)
    (hd : ∀ i, 0 < L i i) (hgram : L * Lᵀ = A) : A.PosDef := by
  rw [← hgram]
  simpa only [transpose_transpose] using
    posDef_transpose_mul_of_isUpperTriangular (R := Lᵀ) hL.transpose (fun i => (hd i).ne')

private structure BidiagonalExample (A L : Mat) : Prop where
  posDef : A.PosDef
  tridiagonal : Tridiagonal A
  matrix_nonneg : ∀ i j, 0 ≤ A i j
  lowerBidiagonal : LowerBidiagonal L
  diag_pos : ∀ i, 0 < L i i
  factor_nonneg : ∀ i j, 0 ≤ L i j
  gram : L * Lᵀ = A

private def factor (t : ℝ) : Mat := !![2, 0, 0; 1, 2, 0; 0, t, 1]
private def band (t : ℝ) : Mat := !![4, 2, 0; 2, 5, 2 * t; 0, 2 * t, t * t + 1]

private lemma band_example (t : ℝ) (ht : 0 ≤ t) : BidiagonalExample (band t) (factor t) := by
  have hL : (factor t).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> norm_num [factor] at *
  have hd (i : Fin 3) : 0 < factor t i i := by fin_cases i <;> norm_num [factor]
  have hgram : factor t * (factor t)ᵀ = band t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [factor, band, Matrix.mul_apply, Fin.sum_univ_three, mul_comm t]
  refine ⟨gram_posDef hL hd hgram, ?_, ?_, ⟨hL, ?_⟩, hd, ?_, hgram⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [band] at *
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [band] <;> positivity
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [factor] at *
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [factor, ht]

/- Both adjacent edges are present; the positive diagonal entries of the factor are `2,2,1`. -/
example : BidiagonalExample !![4, 2, 0; 2, 5, 6; 0, 6, 10] !![2, 0, 0; 1, 2, 0; 0, 3, 1] := by
  convert band_example 3 (by norm_num) using 1 <;> norm_num [band, factor]

/- The zero second edge splits off the last coordinate without losing positive definiteness. -/
example : BidiagonalExample !![4, 2, 0; 2, 5, 0; 0, 0, 1] !![2, 0, 0; 1, 2, 0; 0, 0, 1] := by
  simpa [band, factor] using band_example 0 le_rfl

private noncomputable def dense : Mat := !![4, 2, 2; 2, 2, 1 / 2; 2, 1 / 2, 9 / 4]
private noncomputable def signedFactor : Mat := !![2, 0, 0; 1, 1, 0; 1, -(1 / 2), 1]

/- A nonzero corner permits a negative Cholesky entry, despite positive definiteness and
entrywise nonnegativity of the matrix. -/
private lemma dense_obstruction : dense.PosDef ∧ (∀ i j, 0 ≤ dense i j) ∧ ¬ Tridiagonal dense ∧
    ¬ ∃ L : Mat, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ (∀ i j, 0 ≤ L i j) ∧
      L * Lᵀ = dense := by
  have hT : signedFactor.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> norm_num [signedFactor] at *
  have hd (i : Fin 3) : 0 < signedFactor i i := by fin_cases i <;> norm_num [signedFactor]
  have hgram : signedFactor * signedFactorᵀ = dense := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [signedFactor, dense, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hA := gram_posDef hT hd hgram
  refine ⟨hA, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dense]
  · intro h
    have hh := h 0 2 (Or.inl (by decide))
    norm_num [dense] at hh
  · rintro ⟨L, hL, hdiag, hnonneg, hLA⟩
    have heq : Lᵀ = signedFactorᵀ := ((cholesky_factorization dense).1 hA).unique
      ⟨hL.transpose, hdiag, by simpa only [transpose_transpose] using hLA⟩
      ⟨hT.transpose, hd, by simpa only [transpose_transpose] using hgram⟩
    have hentry : L 2 1 = signedFactor 2 1 := congrArg (fun M : Mat => M 1 2) heq
    have hn := hnonneg 2 1
    rw [hentry] at hn
    norm_num [signedFactor] at hn

-- The tridiagonal theorem supplies a nonnegative factor even when one adjacent edge is zero.
example (t : ℝ) (ht : 0 ≤ t) : (band t).IsCompletelyPositive := by
  have h := band_example t ht
  exact h.posDef.isCompletelyPositive_of_tridiagonal h.matrix_nonneg h.tridiagonal

-- Identify the concrete factor with the unique one supplied by the result.
example (t : ℝ) (ht : 0 ≤ t) (M : Mat) (hM : ∀ i j, 0 ≤ M i j) (hd : ∀ i, 0 < M i i)
    (hz : ∀ i j : Fin 3, i < j ∨ j.val + 1 < i.val → M i j = 0) (hA : band t = M * Mᵀ) :
    M = factor t := by
  have h := band_example t ht
  apply (h.posDef.existsUnique_nonneg_bidiagonal_cholesky h.matrix_nonneg h.tridiagonal).unique
    ⟨hM, hd, hz, hA⟩
  exact ⟨h.factor_nonneg, h.diag_pos, fun i j hij ↦
    hij.elim (fun hlt ↦ h.lowerBidiagonal.1 hlt) (h.lowerBidiagonal.2 i j), h.gram.symm⟩

end BidiagExamples
