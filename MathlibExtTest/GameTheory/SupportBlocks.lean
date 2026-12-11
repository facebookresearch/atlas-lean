/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SupportBlocks
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory
open SupportBlocks SupportEnumeration LemkeHowsonWanted

namespace MathlibExtTest.GameTheory.SupportBlocks

-- With column zero played, even the unused third row ties. The column player's constraints
-- on rows zero and one force those weights to balance, but do not forbid the unused columns
-- from also being best responses. Neither table is constant or a zero-sum normalization.
private def A : Fin 3 → Fin 3 → ℚ := ![![0, 2, -1], ![0, -1, 2], ![0, 1, 1]]
private def B : Fin 3 → Fin 3 → ℚ := ![![0, 1, -1], ![0, -1, 1], ![0, 7, 7]]
private def x : Fin 3 → ℚ := ![1 / 2, 1 / 2, 0]
private def y : Fin 3 → ℚ := ![1, 0, 0]
private def I : Finset (Fin 3) := {0, 1}
private def J : Finset (Fin 3) := {0}

-- The checker computes both LPs with unequal positive support sizes. Growing the label set
-- passes at floor zero but rejects this same vector at any positive tested floor.
example : check A B I J (1 / 2) x y = true ∧ I.card = 2 ∧ J.card = 1 ∧
    check A B Finset.univ J 0 x y = true ∧ check A B Finset.univ J (1 / 100) x y = false ∧
    check A B I J 0 (![3 / 4, 1 / 4, 0]) y = false ∧ (queries A B).length = 49 := by decide +kernel

-- This is a real Nash equilibrium of the rational game, not merely a passing executable test.
example : ∃ (σ τ : StdSimplex ℝ (Fin 3)), σ.weights.support = I ∧ τ.weights.support = J ∧
    IsBimatrixNash (realMatrix A) (realMatrix B) σ τ ∧
    (2 : Fin 3) ∈ bestResponses₁ (realMatrix A) τ ∧
    (1 : Fin 3) ∈ bestResponses₂ (realMatrix B) σ := by
  obtain ⟨σ, τ, hx, hy, hI, hJ, he⟩ := certificate_sound A B I J (by norm_num : (0 : ℚ) < 1 / 2)
    x y (by decide +kernel)
  refine ⟨σ, τ, hI, hJ, he, ?_, ?_⟩
  · simp only [bestResponses₁, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k; simp_rw [hy]; fin_cases k <;> norm_num [Fin.sum_univ_three, realMatrix, A, y]
  · simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k; simp_rw [hx]; fin_cases k <;> norm_num [Fin.sum_univ_three, realMatrix, B, x]

-- In fact the extra row cannot receive positive weight with column zero alone, no matter
-- which certificate is proposed: both unused columns must fail to improve on column zero.
example : ¬ ∃ (σ τ : StdSimplex ℝ (Fin 3)), σ.weights.support = Finset.univ ∧
    τ.weights.support = J ∧ IsBimatrixNash (realMatrix A) (realMatrix B) σ τ := by
  rintro ⟨σ, τ, hi, hj, he⟩
  have hcol := ((isBimatrixNash_iff (realMatrix A) (realMatrix B) σ τ).mp he).2 0
    (Finsupp.mem_support_iff.mp (hj ▸ (by decide +kernel : (0 : Fin 3) ∈ J)))
  simp only [bestResponses₂, Finset.mem_filter, Finset.mem_univ, true_and] at hcol
  have h₁ := hcol 1; have h₂ := hcol 2
  have hpos : 0 < σ.weights 2 := lt_of_le_of_ne (σ.nonneg 2) (Ne.symm (Finsupp.mem_support_iff.mp
    (hi ▸ Finset.mem_univ (2 : Fin 3))))
  norm_num [Fin.sum_univ_three, realMatrix, B] at h₁ h₂; linarith

#print axioms MathlibExt.GameTheory.SupportBlocks.nash_set_eq_union
#print axioms MathlibExt.GameTheory.SupportBlocks.exact_support_iff
#print axioms MathlibExt.GameTheory.SupportBlocks.emitted_iff

end MathlibExtTest.GameTheory.SupportBlocks
