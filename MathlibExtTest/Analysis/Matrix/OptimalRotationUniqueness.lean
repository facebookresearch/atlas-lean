/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.OptimalRotationUniqueness
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Finset

namespace OptimalRotationUniquenessTest

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private def opt {n : ℕ} (A : Sq n) := {R : Sq n | R ∈ specialOrthogonalGroup _ ℝ ∧
  ∀ T ∈ specialOrthogonalGroup _ ℝ, (Aᵀ * T).trace ≤ (Aᵀ * R).trace}

-- The reversing full-rank example has multiple maximizers precisely at a tied minimum.
-- At b=0 it has corank one, but the maximizing rotation is still unique.
example (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 2) :
    (opt (diagonal (![2, -b] : Fin 2 → ℝ))).Nontrivial ↔ b = 2 := by
  let A : Sq 2 := diagonal ![2, -b]
  let s : Fin 2 → ℝ := ![2, b]
  let V : Sq 2 := diagonal ![1, -1]
  have hV : V ∈ orthogonalGroup _ ℝ := by
    dsimp only [V]
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have hp (i : Fin 2) : 0 ≤ s i := by fin_cases i <;> simp [s, hb]
  have hm : Antitone s := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [s] at *
    exact hb'
  have hA : A = 1 * diagonal s * Vᵀ := by
    dsimp only [A, V]
    rw [Matrix.one_mul, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [s]
  have h := (optimal_rotations_nontrivial_iff A 1 V s (one_mem _) hV hp hm hA).2
  have hr : 0 < A.rank := by
    let i : {i : Fin 2 // (![2, -b] : Fin 2 → ℝ) i ≠ 0} := ⟨0, by norm_num⟩
    dsimp only [A]
    rw [rank_diagonal]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hd : A.det = -2 * b := by simp [A, det_diagonal, Fin.prod_univ_two]
  change (opt A).Nontrivial ↔ b = 2
  rw [show (opt A).Nontrivial ↔ _ from h, hd]
  constructor
  · rintro (hl | ⟨_, i, hi, he⟩)
    · omega
    · fin_cases i <;> simp [s, Fin.last] at hi he
      exact he.symm
  · rintro rfl
    exact Or.inr ⟨by norm_num, 0, by decide, by norm_num [s, Fin.last]⟩

-- Two zero singular directions in dimension three really do allow distinct maximizers.
example : (opt (diagonal (![2, 0, 0] : Fin 3 → ℝ))).Nontrivial := by
  let s : Fin 3 → ℝ := ![2, 0, 0]
  let A := diagonal s
  have hp (i : Fin 3) : 0 ≤ s i := by fin_cases i <;> norm_num [s]
  have hm : Antitone s := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [s] at *
  have h := (optimal_rotations_nontrivial_iff A 1 1 s (one_mem _) (one_mem _) hp hm
    (by simp [A])).2
  apply h.mpr (Or.inl ?_)
  have he : ∀ i : Fin 3, s i ≠ 0 ↔ i = 0 := by intro i; fin_cases i <;> norm_num [s]
  simp [A, rank_diagonal, he]

-- With positive determinant a repeated smallest singular value need not destroy uniqueness.
example : (opt (1 : Sq 2)).Nonempty ∧ (opt (1 : Sq 2)).Subsingleton := by
  have h := optimal_rotations_nontrivial_iff (1 : Sq 2) 1 1 (fun _ ↦ 1)
    (one_mem _) (one_mem _) (by simp) monotone_const (by simp)
  refine ⟨h.1, Set.not_nontrivial_iff.mp ?_⟩
  rw [show (opt (1 : Sq 2)).Nontrivial ↔ _ from h.2]
  simp

end OptimalRotationUniquenessTest
