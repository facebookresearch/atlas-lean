/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DiagonalCommutatorFrobeniusBound
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# An equality star, a nonsymmetric matrix, and a diagonal perturbation

For $D=\operatorname{diag}(2,-1,-1)$ the two exceptional pairs form a two-leaf star. Filling
both orientations of both edges gives equality in Lu's bound, strictly below the general
Böttcher–Wenzel upper bound. Filling only one orientation tests a nonsymmetric matrix.
-/

open Matrix Finset
open scoped Matrix.Norms.Frobenius NNReal
namespace Matrix.DiagonalCommutator.Examples

private abbrev F := Fin 3
private def d : F → ℝ := ![2, -1, -1]
private def Y : Matrix F F ℝ := !![0, 1, 1; 1, 0, 0; 1, 0, 0]
private def U : Matrix F F ℝ := !![0, 1, 1; 0, 0, 0; 0, 0, 0]
private def Z : Matrix F F ℝ := !![17, 1, 1; 0, 0, 0; 0, 0, 0]
private def comm (B : Matrix F F ℝ) := diagonal d * B - B * diagonal d
private noncomputable def offMax (B : Matrix F F ℝ) : ℝ≥0 :=
  (univ : Finset (F × F)).sup fun ij ↦ if ij.1 = ij.2 then 0 else ‖B ij.1 ij.2‖₊
private lemma sup_one (B : Matrix F F ℝ) (h : ∀ i j, i ≠ j → ‖B i j‖₊ ≤ 1)
    (e : B 0 1 = 1) : offMax B = 1 := by
  apply le_antisymm
  · refine Finset.sup_le ?_
    rintro ⟨i, j⟩ _; split_ifs with he
    · exact zero_le_one
    · exact h i j he
  · have h₁ := Finset.le_sup (s := (univ : Finset (F × F)))
      (f := fun ij ↦ if ij.1 = ij.2 then (0 : ℝ≥0) else ‖B ij.1 ij.2‖₊) (mem_univ (0, 1))
    exact le_trans (by norm_num [e] : 1 ≤ (if (0 : F) = 1 then (0 : ℝ≥0) else ‖B 0 1‖₊)) h₁
private lemma y_max : offMax Y = 1 := by
  apply sup_one _ _ rfl
  intro i j _; fin_cases i <;> fin_cases j <;> norm_num [Y]
private lemma z_max : offMax Z = 1 := by
  apply sup_one _ _ rfl
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Z]
private lemma sqF (A : Matrix F F ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · apply sum_nonneg; intro i _; apply sum_nonneg; intro j _
    exact Real.rpow_nonneg (norm_nonneg (A i j)) _
private lemma diag_norm : ‖diagonal d‖ ^ 2 = 6 := by
  rw [sqF]; norm_num [d, Fin.sum_univ_three, diagonal_apply]
private lemma y_norm : ‖Y‖ ^ 2 = 4 := by rw [sqF]; norm_num [Y, Fin.sum_univ_three]
private lemma y_comm : ‖comm Y‖ ^ 2 = 36 := by
  rw [sqF]; simp only [comm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  norm_num [Y, d, Fin.sum_univ_three]
private lemma star_equality : ‖comm Y‖ ^ 2 =
    ‖diagonal d‖ ^ 2 * (‖Y‖ ^ 2 + 2 * (offMax Y : ℝ) ^ 2) := by
  rw [y_comm, diag_norm, y_norm, y_max]; norm_num
example : ‖comm Y‖ ^ 2 < 2 * ‖diagonal d‖ ^ 2 * ‖Y‖ ^ 2 := by
  rw [y_comm, diag_norm, y_norm]; norm_num
example : comm Z = comm U ∧ ‖comm U‖ ^ 2 = 18 ∧ offMax Z = 1 := by
  refine ⟨?_, ?_, z_max⟩
  · ext i j; simp only [comm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [d, U, Z]
  · rw [sqF]; simp only [comm, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    norm_num [d, U, Fin.sum_univ_three]

-- Check both halves of the public optimal-constant statement.
example (B : Matrix F F ℝ) : ‖comm B‖ ^ 2 ≤
    ‖diagonal d‖ ^ 2 * (‖B‖ ^ 2 + 2 * (offMax B : ℝ) ^ 2) := least_constant.1 3 d B
example : ¬(∀ n (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
    let b := (univ : Finset (Fin n × Fin n)).sup fun ij ↦
      if ij.1 = ij.2 then 0 else ‖B ij.1 ij.2‖₊
    ‖diagonal a * B - B * diagonal a‖ ^ 2 ≤
      ‖diagonal a‖ ^ 2 * (‖B‖ ^ 2 + 1 * (b : ℝ) ^ 2)) := by
  intro h; have hh : (2 : ℝ) ≤ 1 := least_constant.2 h; linarith

end Matrix.DiagonalCommutator.Examples
