/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SymmetricCommutatorBound

/-! Tests for the real symmetric matrix commutator bound. -/

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Matrix.SymmetricCommutatorBoundTest

private lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

private def diagonalMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

private def exchangeMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private def sharpFamily : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![diagonalMatrix, exchangeMatrix]

private lemma sharpFamily_isSymm (r : Fin 2) : (sharpFamily r).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;> norm_num [sharpFamily, diagonalMatrix, exchangeMatrix]

/-- Both sides attain 16 at the standard two-matrix equality case. -/
private theorem sharp_values :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => r < s),
      ‖sharpFamily r * sharpFamily s - sharpFamily s * sharpFamily r‖ ^ 2) = 16 ∧
      (∑ r, ‖sharpFamily r‖ ^ 2) ^ 2 = 16 := by
  simp_rw [norm_sq_eq_sum]
  constructor <;> norm_num [sharpFamily, diagonalMatrix, exchangeMatrix, Matrix.mul_apply,
    Fin.sum_univ_two, Finset.sum_filter]

/-- A direct client applies the theorem with Mathlib's scoped matrix norm. -/
private theorem sharp_client :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 2 => r < s),
      ‖sharpFamily r * sharpFamily s - sharpFamily s * sharpFamily r‖ ^ 2) ≤
      (∑ r, ‖sharpFamily r‖ ^ 2) ^ 2 :=
  Matrix.sum_commutator_norm_sq_le_of_isSymm sharpFamily sharpFamily_isSymm

private def upperMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private def lowerMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

private def nonsymmetricFamily : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![diagonalMatrix, upperMatrix, lowerMatrix]

private theorem upperMatrix_not_isSymm : ¬upperMatrix.IsSymm := by
  intro h
  have h01 := h.apply (0 : Fin 2) (1 : Fin 2)
  norm_num [upperMatrix] at h01

/-- Without symmetry the commutator side can be 20 while the norm side is 16. -/
private theorem nonsymmetric_values :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 3 => r < s),
      ‖nonsymmetricFamily r * nonsymmetricFamily s - nonsymmetricFamily s * nonsymmetricFamily r‖ ^ 2)
      = 20 ∧ (∑ r, ‖nonsymmetricFamily r‖ ^ 2) ^ 2 = 16 := by
  simp_rw [norm_sq_eq_sum]
  constructor <;> norm_num [nonsymmetricFamily, diagonalMatrix, upperMatrix, lowerMatrix,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two, Finset.sum_filter]

private theorem nonsymmetric_bound_fails :
    ¬ (2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 3 => r < s),
      ‖nonsymmetricFamily r * nonsymmetricFamily s - nonsymmetricFamily s * nonsymmetricFamily r‖ ^ 2)
      ≤ (∑ r, ‖nonsymmetricFamily r‖ ^ 2) ^ 2) := by
  rw [nonsymmetric_values.1, nonsymmetric_values.2]
  norm_num

/-- The theorem applies to the empty family, whose two sides are zero. -/
private theorem empty_client (A : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ) :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 0 => r < s),
      ‖A r * A s - A s * A r‖ ^ 2) ≤ (∑ r, ‖A r‖ ^ 2) ^ 2 :=
  Matrix.sum_commutator_norm_sq_le_of_isSymm A (fun r => Fin.elim0 r)

private theorem empty_values (A : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ) :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 0 => r < s),
      ‖A r * A s - A s * A r‖ ^ 2) = 0 ∧ (∑ r, ‖A r‖ ^ 2) ^ 2 = 0 := by
  simp

private def singletonFamily : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => diagonalMatrix

/-- A nonzero singleton exercises the theorem with an empty pair sum. -/
private theorem singleton_client :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 1 => r < s),
      ‖singletonFamily r * singletonFamily s - singletonFamily s * singletonFamily r‖ ^ 2) ≤
      (∑ r, ‖singletonFamily r‖ ^ 2) ^ 2 := by
  apply Matrix.sum_commutator_norm_sq_le_of_isSymm
  intro r
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [singletonFamily, diagonalMatrix]

private theorem singleton_values :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : Fin 1 => r < s),
      ‖singletonFamily r * singletonFamily s - singletonFamily s * singletonFamily r‖ ^ 2) = 0 ∧
      (∑ r, ‖singletonFamily r‖ ^ 2) ^ 2 = 4 := by
  simp_rw [norm_sq_eq_sum]
  constructor <;> norm_num [singletonFamily, diagonalMatrix, Fin.sum_univ_two, Finset.sum_filter]

end Matrix.SymmetricCommutatorBoundTest
