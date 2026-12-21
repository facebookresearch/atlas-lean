/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.DemkoInverseDecay
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Matrix Polynomial

-- Sharp at distance one: the eigenvalues are 1 and 9, s = 3, q = 1/2 and C = 8/9.
-- The actual magnitude 4/9 attains Cq, distinguishing this constant from 2/a.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![5, 4; 4, 5]
    |A⁻¹ 0 1| ≤ 4 / 9 ∧ |A⁻¹ 0 1| = 4 / 9 := by
  intro A
  have herm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have values (k) : herm.eigenvalues k = 1 ∨ herm.eigenvalues k = 9 := by
    have root := (mem_spectrum_iff_isRoot_charpoly.mp
      (herm.eigenvalues_mem_spectrum_real k)).eq_zero
    rw [charpoly_fin_two] at root
    norm_num [A, trace, det_fin_two, Fin.sum_univ_two] at root
    have eq : (herm.eigenvalues k - 1) * (herm.eigenvalues k - 9) = 0 := by linarith only [root]
    simpa [sub_eq_zero] using mul_eq_zero.mp eq
  have pos : A.PosDef := herm.posDef_iff_eigenvalues_pos.mpr fun k ↦ by
    rcases values k with e | e <;> rw [e] <;> norm_num
  constructor
  · have band : ∀ i j : Fin 2, 1 < Nat.dist i.val j.val → A i j = 0 := by
      intro i j h; fin_cases i <;> fin_cases j <;> norm_num [Nat.dist] at h
    have spec (k) : herm.eigenvalues k ∈ Set.Icc 1 9 := by
      rcases values k with e | e <;> rw [e] <;> norm_num
    have h := pos.abs_inv_apply_le_of_banded (w := 1) (a := 1) (b := 9) (by decide) band
      (by norm_num) (by norm_num) spec 0 1 (by decide)
    have sq : Real.sqrt 9 = 3 :=
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num [Nat.dist, sq] at h ⊢; exact h
  · have inv : A⁻¹ = !![5 / 9, -4 / 9; -4 / 9, 5 / 9] := by
      apply inv_eq_left_inv; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply]
    rw [inv]; norm_num

-- At half-bandwidth two, a separation of three uses the real exponent 3/2, not floor(3/2).
example {A : Matrix (Fin 4) (Fin 4) ℝ} (pos : A.PosDef)
    (band : ∀ i j, 2 < Nat.dist i.val j.val → A i j = 0)
    (bounds : ∀ k, pos.isHermitian.eigenvalues k ∈ Set.Icc 1 4) :
    |A⁻¹ 0 3| ≤ (9 / 8 : ℝ) * (1 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
  have h := pos.abs_inv_apply_le_of_banded (w := 2) (by decide) band
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4) bounds 0 3 (by decide)
  have sq : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [Nat.dist, sq] at h ⊢; exact h
