/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HornSingularSpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Matrix Polynomial Complex Finset

-- All three eigenvalues have modulus 2, strictly between the second and third singular
-- values 4 and 1/4. Thus splitting the two largest singular values cannot work here.
example : ∃ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsUpperTriangular ∧
    A.charpoly = (X - C (2 * I)) * (X + 2) * (X - 2) ∧
    A 0 0 = 2 * I ∧ A 1 1 = -2 ∧ A 2 2 = 2 ∧
    A.toEuclideanLin.singularValues 0 = 8 ∧ A.toEuclideanLin.singularValues 1 = 4 ∧
    A.toEuclideanLin.singularValues 2 = 1 / 4 := by
  let s : Fin 3 → ℝ := ![8, 4, 1 / 4]
  let l : Fin 3 → ℂ := ![2 * I, -2, 2]
  have mods (i : Fin 3) : ‖l i‖ = 2 := by fin_cases i <;> norm_num [l, norm_mul]
  have hs : Antitone s := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [s] at *
  have hl : Antitone (fun i ↦ ‖l i‖) := by intro i j _; simp only [mods, le_refl]
  have ps (i) : 0 < s i := by fin_cases i <;> norm_num [s]
  have pl (i) : l i ≠ 0 := norm_pos_iff.mp (by rw [mods]; norm_num)
  have pre (k : ℕ) (h : k ≤ 3) : (∏ i : Fin 3 with i.val < k, ‖l i‖) ≤
      ∏ i : Fin 3 with i.val < k, s i := by
    simp only [prod_filter, Fin.prod_univ_succ, mods]
    interval_cases k <;> norm_num [s]
  have total : (∏ i, ‖l i‖) = ∏ i, s i := by norm_num [Fin.prod_univ_succ, mods, s]
  obtain ⟨A, tri, diag, sv⟩ := exists_upperTriangular_diag_singularValues s l hs hl ps pl pre total
  refine ⟨A, tri, ?_, diag 0, diag 1, diag 2, sv 0, sv 1, sv 2⟩
  rw [charpoly_of_isUpperTriangular A tri]; simp [diag, l, Fin.prod_univ_succ, map_ofNat]; ring

-- Weak inequalities allow equality in a proper prefix and repeated singular values.
example (a : ℝ) (ha : 0 < a) : ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
    A.IsUpperTriangular ∧ (∀ i, A i i = (a : ℂ) * I) ∧
      ∀ i : Fin 2, A.toEuclideanLin.singularValues i = a := by
  have norm : ‖(a : ℂ) * I‖ = a := by simp [abs_of_pos ha]
  apply exists_upperTriangular_diag_singularValues (fun _ ↦ a) (fun _ ↦ (a : ℂ) * I)
  · exact antitone_const
  · exact antitone_const
  · exact fun _ ↦ ha
  · exact fun _ ↦ norm_pos_iff.mp (norm.trans_gt ha)
  · intro k _; simp only [norm, le_refl]
  · simp only [norm]
