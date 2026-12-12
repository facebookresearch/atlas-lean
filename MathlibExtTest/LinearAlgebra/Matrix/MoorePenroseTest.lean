/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.MoorePenroseSpectral

open Matrix

private def rectangular : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 2, 0; 0, 0, 0]

private noncomputable def rectangularInverse : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1 / 5, 0; 2 / 5, 0; 0, 0]

private theorem rectangular_penrose : IsMoorePenroseInverse rectangular rectangularInverse := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rectangular, rectangularInverse, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem rectangular_moorePenrose : moorePenrose rectangular = rectangularInverse :=
  rectangular_penrose.eq_moorePenrose.symm

private theorem rectangular_moorePenrose_penrose : IsMoorePenroseInverse rectangular (moorePenrose rectangular) :=
  isMoorePenroseInverse_moorePenrose rectangular

private def reflexiveInverse : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, 0; 0, 0]

-- The first three equations allow another inverse. The fourth excludes it.
private theorem reflexiveInverse_fails_fourth_penrose :
    rectangular * reflexiveInverse * rectangular = rectangular ∧
    reflexiveInverse * rectangular * reflexiveInverse = reflexiveInverse ∧
    (rectangular * reflexiveInverse)ᵀ = rectangular * reflexiveInverse ∧
    reflexiveInverse ≠ rectangularInverse ∧
    ¬ IsMoorePenroseInverse rectangular reflexiveInverse := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rectangular, reflexiveInverse, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rectangular, reflexiveInverse, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rectangular, reflexiveInverse, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h
    have hentry := congrArg (fun (M : Matrix (Fin 3) (Fin 2) ℝ) => M 0 0) h
    norm_num [rectangularInverse, reflexiveInverse] at hentry
  · intro h
    have hentry := congrArg (fun (M : Matrix (Fin 3) (Fin 3) ℝ) => M 0 1) h.2.2.2
    norm_num [rectangular, reflexiveInverse, Matrix.mul_apply, Fin.sum_univ_succ] at hentry

private theorem zero_moorePenrose : moorePenrose (0 : Matrix (Fin 2) (Fin 3) ℝ) = 0 := by simp

private theorem emptyRows_moorePenrose (A : Matrix (Fin 0) (Fin 3) ℝ) : moorePenrose A = 0 := by
  have hA : A = 0 := by
    ext i
    exact i.elim0
  simpa only [hA] using (moorePenrose_zero (ι := Fin 0) (κ := Fin 3))

private def invertible : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1; 0, 1]

private theorem invertible_moorePenrose :
    moorePenrose invertible = !![1 / 2, -(1 / 2); 0, 1] := by
  have h : IsUnit invertible := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    norm_num [invertible]
  rw [moorePenrose_eq_inv_of_isUnit h]
  apply inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [invertible, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

private theorem singularSymmetric_moorePenrose : moorePenrose (diagonal (![2, 0] : Fin 2 → ℝ)) =
    spectralPseudoInverse (diagonal (![2, 0] : Fin 2 → ℝ)) := by
  apply IsSymm.moorePenrose_eq_spectralPseudoInverse
  change (diagonal (![2, 0] : Fin 2 → ℝ))ᵀ = diagonal ![2, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]

-- The rectangular row `[1, 0]` has Moore–Penrose inverse its transpose.
private theorem row_moorePenrose : moorePenrose (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) = !![1; 0] := by
  symm
  apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
