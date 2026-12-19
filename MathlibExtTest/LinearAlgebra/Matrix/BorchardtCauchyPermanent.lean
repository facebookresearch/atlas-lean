/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BorchardtCauchyPermanent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Borchardt's identity

For the Hilbert matrices of sizes two and three we compute the determinant, permanent and
Hadamard-square determinant independently. Repeated parameters are allowed; a zero denominator
is not, as the final example shows.
-/

namespace BCauchy.Examples

open Equiv

noncomputable section

private def cauchy {n : ℕ} (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (x i + y j)⁻¹

-- Enumerate permutations by the image of 0, then permute the remaining indices.
private lemma sum_perm_succ {n : ℕ} (f : Perm (Fin (n + 1)) → ℂ) :
    ∑ σ, f σ = ∑ i, ∑ τ, f (Perm.decomposeFin.symm (i, τ)) := by
  rw [← Perm.decomposeFin.symm.sum_comp f, Fintype.sum_prod_type]

private lemma permanent_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  simp [Matrix.permanent, sum_perm_succ (n := 1), Fin.sum_univ_two, Fin.prod_univ_two]

private lemma permanent_three (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.permanent = M 0 0 * (M 1 1 * M 2 2 + M 2 1 * M 1 2) +
      M 1 0 * (M 0 1 * M 2 2 + M 2 1 * M 0 2) +
      M 2 0 * (M 0 1 * M 1 2 + M 1 1 * M 0 2) := by
  have sum_one (f : Perm (Fin 1) → ℂ) : ∑ σ, f σ = f 1 := by
    simp [Subsingleton.elim (default : Perm (Fin 1)) 1]
  have image_two (i : Fin 3) (τ : Perm (Fin 2)) :
      Perm.decomposeFin.symm (i, τ) 2 = swap 0 i (τ 1).succ :=
    Perm.decomposeFin_symm_apply_succ τ i 1
  simp only [Matrix.permanent, sum_perm_succ (n := 2), sum_perm_succ (n := 1), sum_one,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_three, Perm.decomposeFin_symm_of_one]
  norm_num [image_two, Equiv.swap_apply_def]
  ring

-- In size two the identity is a difference of squares, even for non-Cauchy matrices.
example (M : Matrix (Fin 2) (Fin 2) ℂ) : (M.hadamard M).det = M.det * M.permanent := by
  simp only [Matrix.det_fin_two, Matrix.hadamard_apply, permanent_two]
  ring

private def hilbertTwo := cauchy ![0, 1] ![1, 2]

example : hilbertTwo = !![1, 1 / 2; 1 / 2, 1 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hilbertTwo, cauchy]

private lemma hilbertTwo_det : hilbertTwo.det = 1 / 12 := by
  norm_num [Matrix.det_fin_two, hilbertTwo, cauchy]

example : hilbertTwo.permanent = 7 / 12 := by
  norm_num [permanent_two, hilbertTwo, cauchy]

example : (hilbertTwo.hadamard hilbertTwo).det = 7 / 144 := by
  norm_num [Matrix.det_fin_two, Matrix.hadamard_apply, hilbertTwo, cauchy]

example : hilbertTwo.det ^ 2 = 1 / 144 := by
  norm_num [hilbertTwo_det]

example : (hilbertTwo * hilbertTwo).det = 1 / 144 := by
  norm_num [Matrix.det_mul, hilbertTwo_det]

private def hilbertThree := cauchy ![0, 1, 2] ![1, 2, 3]

example : (hilbertThree.hadamard hilbertThree).det = hilbertThree.det * hilbertThree.permanent :=
  Matrix.Borchardt.det_hadamard_self ![0, 1, 2] ![1, 2, 3] (by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num)

example : hilbertThree.det = 1 / 2160 := by
  norm_num [Matrix.det_fin_three, hilbertThree, cauchy]

example : hilbertThree.permanent = 647 / 2160 := by
  norm_num [permanent_three, hilbertThree, cauchy]

example : (hilbertThree.hadamard hilbertThree).det = 647 / 4665600 := by
  norm_num [Matrix.det_fin_three, Matrix.hadamard_apply, hilbertThree, cauchy]

-- Repeating a row parameter does not force any denominator to vanish.
private def repeatedRow := cauchy ![0, 0] ![1, 2]

example : (repeatedRow.hadamard repeatedRow).det = repeatedRow.det * repeatedRow.permanent :=
  Matrix.Borchardt.det_hadamard_self ![0, 0] ![1, 2] (by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num)

example : repeatedRow.det = 0 := by
  norm_num [Matrix.det_fin_two, repeatedRow, cauchy]

example : repeatedRow.permanent = 1 := by
  norm_num [permanent_two, repeatedRow, cauchy]

example : (repeatedRow.hadamard repeatedRow).det = 0 := by
  norm_num [Matrix.det_fin_two, Matrix.hadamard_apply, repeatedRow, cauchy]

example (x y : Fin 0 → ℂ) :
    let M := cauchy x y
    (M.hadamard M).det = 1 ∧ M.det = 1 ∧ M.permanent = 1 :=
  ⟨Matrix.det_isEmpty, Matrix.det_isEmpty, Matrix.permanent_isEmpty⟩

section ZeroDenominator

-- The sole zero denominator is the middle one. Lean assigns it inverse zero.
private def zeroDenom := cauchy ![0, 1, 3] ![-2, -1, 1]

example (i j : Fin 3) : (![0, 1, 3] i + ![-2, -1, 1] j : ℂ) = 0 ↔ i = 1 ∧ j = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num

example : zeroDenom 1 1 = 0 := by
  norm_num [zeroDenom, cauchy]

private lemma zeroDenom_det : zeroDenom.det = -9 / 8 := by
  norm_num [Matrix.det_fin_three, zeroDenom, cauchy]

private lemma zeroDenom_permanent : zeroDenom.permanent = -7 / 8 := by
  norm_num [permanent_three, zeroDenom, cauchy]

private lemma zeroDenom_sq_det : (zeroDenom.hadamard zeroDenom).det = 27 / 64 := by
  norm_num [Matrix.det_fin_three, Matrix.hadamard_apply, zeroDenom, cauchy]

private lemma zeroDenom_rhs : zeroDenom.det * zeroDenom.permanent = 63 / 64 := by
  norm_num [zeroDenom_det, zeroDenom_permanent]

private lemma wrong_zero_denom :
    (zeroDenom.hadamard zeroDenom).det ≠ zeroDenom.det * zeroDenom.permanent := by
  norm_num [zeroDenom_sq_det, zeroDenom_rhs]

end ZeroDenominator

end

end BCauchy.Examples
