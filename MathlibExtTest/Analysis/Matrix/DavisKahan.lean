/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.DavisKahan
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Concrete boundary and eigenvalue-crossing tests for the population-gap bounds. -/

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

-- The leading axes are perpendicular. For `t > 0` the ordered perturbed eigenvalues
-- have crossed in the coordinate basis; at `t = 0` the perturbed spectrum has no gap.
example (t : ℝ) (ht : 0 ≤ t) :
    let A := diagonal (![3, 1] : Fin 2 → ℝ)
    let B := diagonal (![2 - t, 2 + t] : Fin 2 → ℝ)
    1 ≤ 2 * min ‖(B - A).toEuclideanLin.toContinuousLinearMap‖ ‖B - A‖ / 2 := by
  intro A B
  let lam : Fin 2 → ℝ := ![3, 1]
  let μ : Fin 2 → ℝ := ![2 + t, 2 - t]
  let P : orthogonalGroup (Fin 2) ℝ :=
    ⟨1, (mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by simp)⟩
  let Q : orthogonalGroup (Fin 2) ℝ :=
    ⟨!![0, 1; 1, 0], (mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two])⟩
  let e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hA : A.IsHermitian := isHermitian_diagonal _
  have hB : B.IsHermitian := isHermitian_diagonal _
  have hlam : Antitone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · norm_num [lam]
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    · exact le_rfl
  have hμ : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · change 2 - t ≤ 2 + t
      linarith
    · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hij).elim
    · exact le_rfl
  have hP : A * (P : Matrix (Fin 2) (Fin 2) ℝ) =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * diagonal lam := by simp [A, P, lam]
  have hQ : B * (Q : Matrix (Fin 2) (Fin 2) ℝ) =
      (Q : Matrix (Fin 2) (Fin 2) ℝ) * diagonal μ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Q, μ, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hgap : ∀ i : Fin 2, i ∉ Set.range e → ∀ j : Fin 1, (2 : ℝ) ≤ |lam (e j) - lam i| := by
    intro i hi j
    fin_cases i
    · exact (hi ⟨0, rfl⟩).elim
    · have hj : e j = 0 := rfl
      norm_num [hj, lam]
  let X := (P : Matrix (Fin 2) (Fin 2) ℝ).submatrix id e
  let Y := (Q : Matrix (Fin 2) (Fin 2) ℝ).submatrix id e
  have hcross : Yᵀ * X = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [X, Y, P, Q, e, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Matrix.one_apply, Fin.sum_univ_two]
    rfl
  have hsin : sinPrincipalAnglesNorm X Y = 1 := by
    have hsv : (Yᵀ * X).toEuclideanLin.singularValues = 0 := by
      rw [hcross, map_zero, LinearMap.singularValues_zero]
    unfold sinPrincipalAnglesNorm
    rw [hsv]
    simp [Matrix.frobenius_norm_def]
  have hs :=
    (davisKahan_sinTheta A B hA hB P Q lam μ hlam hμ hP hQ e (by norm_num) hgap).1
  change sinPrincipalAnglesNorm X Y ≤
    2 * min (Real.sqrt ((1 : ℕ) : ℝ) *
      ‖(B - A).toEuclideanLin.toContinuousLinearMap‖) ‖B - A‖ / 2 at hs
  simpa only [hsin, Nat.cast_one, Real.sqrt_one, one_mul] using hs

-- A full-space block has no exterior eigenvalues. With zero perturbation, opposite
-- signed frames must still be aligned exactly; comparing them without a rotation fails.
example :
    sinPrincipalAnglesNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) = 0 ∧
      ∃ O : orthogonalGroup (Fin 1) ℝ,
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) * (O : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let P : orthogonalGroup (Fin 1) ℝ :=
    ⟨1, (mem_orthogonalGroup_iff (Fin 1) ℝ).mpr (by simp)⟩
  let Q : orthogonalGroup (Fin 1) ℝ :=
    ⟨-1, (mem_orthogonalGroup_iff (Fin 1) ℝ).mpr (by simp)⟩
  let lam : Fin 1 → ℝ := fun _ ↦ 0
  let e : Fin 1 ↪ Fin 1 := Function.Embedding.refl _
  have hA : A.IsHermitian := isHermitian_zero
  have hlam : Antitone lam := fun _ _ _ ↦ le_rfl
  have hP : A * (P : Matrix (Fin 1) (Fin 1) ℝ) =
      (P : Matrix (Fin 1) (Fin 1) ℝ) * diagonal lam := by simp [A, lam]
  have hQ : A * (Q : Matrix (Fin 1) (Fin 1) ℝ) =
      (Q : Matrix (Fin 1) (Fin 1) ℝ) * diagonal lam := by simp [A, lam]
  have hgap : ∀ i : Fin 1, i ∉ Set.range e → ∀ j : Fin 1, (7 : ℝ) ≤ |lam (e j) - lam i| := by
    intro i hi _
    exact (hi ⟨i, rfl⟩).elim
  obtain ⟨hs, O, hO⟩ :=
    davisKahan_sinTheta A A hA hA P Q lam lam hlam hlam hP hQ e (by norm_num) hgap
  change sinPrincipalAnglesNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) ≤ _ at hs
  change ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ) * (O : Matrix (Fin 1) (Fin 1) ℝ) - 1‖ ≤ _ at hO
  have hz : ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ) * (O : Matrix (Fin 1) (Fin 1) ℝ) - 1‖ ≤ 0 := by
    simpa using hO
  refine ⟨le_antisymm (by simpa using hs) (norm_nonneg _), O, ?_⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
