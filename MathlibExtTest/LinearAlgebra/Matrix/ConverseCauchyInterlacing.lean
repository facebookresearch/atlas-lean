/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ConverseCauchyInterlacing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the real symmetric one-step interlacing converse -/

open Matrix Finset Polynomial

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,2]
private abbrev a : Fin 2 → ℝ := ![3,1]
private abbrev b : Fin 3 → ℝ := ![3,3,0]

-- A genuinely non-diagonal leading block, with coincident large and small eigenvalues.
-- Check an off-diagonal entry of the actual block and the new corner forced by trace.
example : ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.IsSymm ∧ B 0 1 = 1 ∧ B 2 2 = 2 ∧
    B.charpoly = ∏ j, (X - C (b j)) := by
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hχ : A.charpoly = ∏ i, (X - C (a i)) := by
    rw [Matrix.charpoly, det_fin_two]
    simp [A, a, Fin.prod_univ_two, map_ofNat]; ring
  obtain ⟨B, hs, hlead, hB⟩ := exists_symmetric_border_of_interlacing A hA a b hχ
    (by intro i; fin_cases i <;> norm_num [a, b])
  have equal (i j : Fin 2) : B i.castSucc j.castSucc = A i j := congrFun (congrFun hlead i) j
  have tr : B.trace = ∑ i, b i := by
    have e : B.charpoly = (diagonal b).charpoly := hB.trans (charpoly_diagonal b).symm
    rw [B.trace_eq_neg_charpoly_nextCoeff, e, ← trace_eq_neg_charpoly_nextCoeff, trace_diagonal]
  norm_num [Matrix.trace, Fin.sum_univ_three, b] at tr
  change (∑ i : Fin 3, B i i) = 6 at tr
  rw [Fin.sum_univ_three] at tr
  have e₀ : B 0 0 = 2 := equal 0 0
  have e₁ : B 1 1 = 2 := equal 1 1
  exact ⟨B, hs, equal 0 1, by linarith, hB⟩

-- The input itself has a repeated eigenvalue; two consecutive inequalities are equalities.
example : let a : Fin 3 → ℝ := ![2,2,0]
    let b : Fin 4 → ℝ := ![4,2,2,-1]
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, B.IsSymm ∧ B.submatrix Fin.castSucc Fin.castSucc = diagonal a ∧
      B.charpoly = ∏ j, (X - C (b j)) := by
  intro a b
  exact exists_symmetric_border_of_interlacing (diagonal a) (isSymm_diagonal _) a b
    (charpoly_diagonal _) (by intro i; fin_cases i <;> norm_num [a, b])

-- A completely collapsed list must also work, with no nonzero gap to divide by.
example (c : ℝ) (a : Fin 2 → ℝ) (h : ∀ i, a i = c) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.IsSymm ∧ B.submatrix Fin.castSucc Fin.castSucc = diagonal a ∧
      B.charpoly = (X - C c) ^ 3 := by
  obtain ⟨B, hs, hA, hp⟩ := exists_symmetric_border_of_interlacing (diagonal a)
    (isSymm_diagonal _) a (fun _ ↦ c) (charpoly_diagonal _) (by simp [h])
  exact ⟨B, hs, hA, by simpa using hp⟩
