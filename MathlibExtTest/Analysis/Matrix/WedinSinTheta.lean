/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.WedinSinTheta
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped Matrix Matrix.Norms.Frobenius

-- The trial left vector lies entirely in the unmatched third direction; the trial right
-- vector is exact. The gap to the only other paired singular value is 9, but using 9
-- without the gap to zero would make Wedin's inequality false.
example :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 10; 0, 0]
    let U : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    let V : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let energy := sinPrincipalAnglesNorm U X ^ 2 + sinPrincipalAnglesNorm V V ^ 2
    let residual := ‖A * V - X‖ ^ 2 + ‖Aᵀ * X - V‖ ^ 2
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 * energy ≤ residual) ∧ ¬ 9 ^ 2 * energy ≤ residual := by
  intro A U V X energy residual
  let P : orthogonalGroup (Fin 3) ℝ := 1
  let Q : orthogonalGroup (Fin 2) ℝ := 1
  let e : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim ..⟩
  let f : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim ..⟩
  let s : Fin 2 → ℝ := ![1, 10]
  have ez (i : Fin 1) : e i = 0 := rfl
  have fz (i : Fin 1) : f i = 0 := rfl
  have u : (P : Matrix (Fin 3) (Fin 3) ℝ).submatrix id e = U := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, ez, U, Matrix.one_apply, submatrix_apply]
  have v : (Q : Matrix (Fin 2) (Fin 2) ℝ).submatrix id f = V := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Q, fz, V, Matrix.one_apply, submatrix_apply]
  have hx : Xᵀ * X = 1 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [X, Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hv : Vᵀ * V = 1 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [V, Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Matrix.one_apply]
  constructor
  · intro δ hd hg
    have h := wedin_sinTheta A P Q s (by intro i; fin_cases i <;> norm_num [s]) (by
      simp only [P, Q, Submonoid.coe_one, transpose_one, Matrix.one_mul, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, s]) e f (fun _ ↦ rfl)
      X V hx hv (fun _ ↦ 1) hd (fun _ ↦ hg) (by
        intro i _ hi j; fin_cases i
        · exact (hi ⟨0, rfl⟩).elim
        · exact hg.trans (by norm_num [s]))
    simpa only [u, v, diagonal_one, Matrix.mul_one, energy, residual] using h
  · have h1 := sinPrincipalAnglesNorm_sq_eq_sum_compl P e X hx
    have h2 := sinPrincipalAnglesNorm_sq_eq_sum_compl Q f V hv
    simp only [u] at h1; simp only [v] at h2
    have ec : (univ.map e)ᶜ = ({1, 2} : Finset (Fin 3)) := by
      ext i; fin_cases i <;> norm_num [mem_map, ez]
    have fc : (univ.map f)ᶜ = ({1} : Finset (Fin 2)) := by
      ext i; fin_cases i <;> norm_num [mem_map, fz]
    rw [ec] at h1; rw [fc] at h2
    conv_rhs at h1 => norm_num [P, X, Fin.sum_univ_succ]
    conv_rhs at h2 => norm_num [Q, V, Fin.sum_univ_succ]
    have val : residual = 3 := by
      norm_num [residual, ← EckartYoungFrobenius.frobSq_eq_norm_sq, EckartYoungFrobenius.frobSq,
        A, X, V, Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Matrix.sub_apply]
    norm_num [energy, h1, h2, val]

-- At a paired complementary singular value the leading constant is sharp: both unit
-- vectors rotate to the second coordinate, and each residual has norm 2.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![8, 3]
    let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    2 ^ 2 * (sinPrincipalAnglesNorm U X ^ 2 + sinPrincipalAnglesNorm U X ^ 2) =
      ‖A * X - X * diagonal (fun _ : Fin 1 ↦ (5 : ℝ))‖ ^ 2 +
        ‖Aᵀ * X - X * diagonal (fun _ : Fin 1 ↦ (5 : ℝ))‖ ^ 2 := by
  intro A U X
  have cross : Xᵀ * U = 0 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [X, U, Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ]
  have sv : (Xᵀ * U).toEuclideanLin.singularValues = 0 := by
    rw [cross, map_zero, LinearMap.singularValues_zero]
  have angle : sinPrincipalAnglesNorm U X = 1 := by
    unfold sinPrincipalAnglesNorm; rw [sv]; simp [frobenius_norm_def]
  norm_num [angle, ← EckartYoungFrobenius.frobSq_eq_norm_sq, EckartYoungFrobenius.frobSq,
    A, X, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.sum_univ_succ, Matrix.sub_apply]
