/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OddSupportSkewOptima
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Four actions, an optimum of support three, and the role of uniqueness -/

open Convexity Matrix MathlibExt.GameTheory

namespace MathlibExtTest.OddSupportSkewOptima

-- A three-cycle with one further action strictly worse for the column player.
private def game : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, -1, -1; -1, 0, 1, -1; 1, -1, 0, -1; 1, 1, 1, 0]

private noncomputable def cycleMix : StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![1/3, 1/3, 1/3, 0]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_four]

private theorem solves : IsSymmetricZeroSumSolution game cycleMix := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [game]
  · intro i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, game, cycleMix]

private theorem unique_solution (q : StdSimplex ℝ (Fin 4))
    (hq : IsSymmetricZeroSumSolution game q) : q = cycleMix := by
  have h₀ := hq.2 0
  have h₁ := hq.2 1
  have h₂ := hq.2 2
  have h₃ := q.weights_nonneg 3
  have hs := q.total_of_fintype
  rw [Fin.sum_univ_four] at hs
  norm_num [game, mulVec, dotProduct, Fin.sum_univ_four] at h₀ h₁ h₂
  ext i
  fin_cases i <;> norm_num [cycleMix] <;> linarith

example : Odd cycleMix.weights.support.card ∧ 0 < (game *ᵥ cycleMix.weights) 3 :=
  ⟨solves.odd_support_of_unique unique_solution,
    solves.strict_off_support_of_unique unique_solution (i := 3) (by norm_num [cycleMix])⟩

example : cycleMix.weights.support.card = 3 := by
  have h : cycleMix.weights.support = {0, 1, 2} := by
    ext i
    fin_cases i <;> norm_num [Finsupp.mem_support_iff, cycleMix]
  rw [h]; decide

-- Without uniqueness even support is possible: all strategies solve the zero game.
private noncomputable def fair : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1/2)
  nonneg _ := by norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_two]

example : IsSymmetricZeroSumSolution 0 fair ∧ fair.weights.support.card = 2 := by
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  have h : fair.weights.support = Finset.univ := by ext; simp [fair]
  simp [h]

end MathlibExtTest.OddSupportSkewOptima
