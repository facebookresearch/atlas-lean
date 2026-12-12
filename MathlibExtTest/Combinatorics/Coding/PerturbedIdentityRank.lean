/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.PerturbedIdentityRank
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Indefiniteness, equality, and a sharp symmetric-square rank test -/

namespace Matrix.PerturbedIdentityTests

open Finset Real

private def equi (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i = j then 1 else x
private lemma symm (x : ℝ) : (equi x).IsSymm := IsSymm.ext fun i j ↦ by simp [equi, eq_comm]
private lemma diag_one (x : ℝ) (i : Fin 3) : equi x i i = 1 := by simp [equi]
private lemma off {x : ℝ} (i j : Fin 3) (h : i ≠ j) : |equi x i j| ≤ |x| := by simp [equi, h]

-- The negative quadratic form in direction (1,1,1) rules out PSD even in the small-error regime.
example : ¬(equi (-4 / 7)).PosSemidef ∧ 2 ≤ (equi (-4 / 7)).rank := by
  constructor
  · intro h
    have hq := h.dotProduct_mulVec_nonneg (1 : Fin 3 → ℝ)
    norm_num [dotProduct, mulVec, equi, Fin.sum_univ_succ] at hq
  · have hhalf := (perturbedIdentity_rank (equi (-4 / 7)) (by decide) (symm _) (diag_one _)
        (abs_nonneg _) off).2
    have hε : |(-4 / 7 : ℝ)| ≤ 1 / √3 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, div_pow 1 (√3) 2, sq_sqrt (by norm_num)]
      norm_num
    have hl := hhalf hε
    by_contra! ht
    have : ((equi (-4 / 7)).rank : ℝ) ≤ 1 := by
      exact_mod_cast (show (equi (-4 / 7)).rank ≤ 1 by omega)
    linarith

-- The normalized three-point simplex has rank exactly two, attaining the denominator bound.
private lemma simplex_rank : (equi (-1 / 2)).rank = 2 := by
  let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]
  let V : Matrix (Fin 2) (Fin 3) ℝ := !![1, -1 / 2, -1 / 2; -1 / 2, 1, -1 / 2]
  have hfac : equi (-1 / 2) = U * V := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [equi, U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have h := (perturbedIdentity_rank (equi (-1 / 2)) (by decide) (symm _) (diag_one _)
    (abs_nonneg _) off).1
  have hden : (2 : ℝ) = 3 / (1 + (3 - 1) * |(-1 / 2 : ℝ)| ^ 2) := by norm_num
  have hlo := hden.trans_le h
  apply le_antisymm _ (Nat.cast_le.mp hlo)
  rw [hfac]
  exact (rank_mul_le_left U V).trans (rank_le_card_width U)

-- Entrywise squaring changes rank from two to three and realizes the multiset upper bound.
example : ((equi (-1 / 2)).map (· ^ 2)).rank = 3 := by
  obtain ⟨hl, hu⟩ := perturbedIdentity_power_rank (equi (-1 / 2)) (by decide) (symm _) (diag_one _)
    (abs_nonneg _) off 2
  rw [simplex_rank] at hu
  refine le_antisymm (hu.trans (by rw [Nat.multichoose_eq]; decide)) ?_
  by_contra! h
  have h' : ((((equi (-1 / 2)).map (· ^ 2)).rank : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (show ((equi (-1 / 2)).map (· ^ 2)).rank ≤ 2 by omega)
  exact (not_le.mpr (by norm_num : (2 : ℝ) < 3 / (1 + (3 - 1) * (|(-1 / 2 : ℝ)| ^ 2) ^ 2)))
    (hl.trans h')

end Matrix.PerturbedIdentityTests
