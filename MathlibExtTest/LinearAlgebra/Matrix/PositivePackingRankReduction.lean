/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PositivePackingRankReduction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Matrix.PackingReductionTests

open scoped MatrixOrder

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ
private noncomputable def row : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

-- One observation of the identity has a rank-one representative, strictly below its original rank.
example : ∃ Y : M, Y.PosSemidef ∧ Y ≤ 1 ∧ row * Y * rowᵀ = 1 ∧
    Y.rank = 1 ∧ Y.rank < (1 : M).rank := by
  have hc : row * (1 : M) * rowᵀ = 1 := by
    rw [Matrix.mul_one]; ext i j; fin_cases i; fin_cases j
    norm_num [row, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨Y, hy, hle, _, he, hr, _⟩ :=
    exists_posSemidef_le_same_compression_minRank row (1 : M) PosSemidef.one
  rw [hc] at he hr; rw [rank_one, Fintype.card_fin] at hr
  exact ⟨Y, hy, hle, he, hr, by rw [hr, rank_one, Fintype.card_fin]; decide⟩

-- The identity observation forbids any change, even for a singular input.
example {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) (hX : X.PosSemidef) :
    ∃ Y : Matrix n n ℝ, Y.PosSemidef ∧ Y ≤ X ∧ Y = X ∧ Y.rank = X.rank := by
  obtain ⟨Y, hy, hle, hrow, _, hr, _⟩ :=
    exists_posSemidef_le_same_compression_minRank (1 : Matrix n n ℝ) X hX
  simp only [Matrix.one_mul, transpose_one, Matrix.mul_one] at hrow hr
  exact ⟨Y, hy, hle, hrow, hr⟩

-- A zero observation allows rank zero for an attained optimizer on the entire PSD cone.
example (X : M) (hx : X.PosSemidef) : ∃ Y : M, Y.PosSemidef ∧ Y ≤ X ∧ Y.rank = 0 := by
  let K : Matrix (Fin 1) (Fin 2) ℝ := 0
  let S : Set M := {A | A.PosSemidef}
  let F (B : Matrix (Fin 1) (Fin 1) ℝ) := B.trace
  have hmax : IsMaxOn (fun Z => F (K * Z * Kᵀ)) S X := isMaxOn_iff.mpr fun _ _ => by simp [K]
  obtain ⟨Y, _, hy, hle, _, hr, _, _⟩ :=
    exists_isMaxOn_same_compression_rank_le K F S (fun _ _ _ hy _ => hy) hx hx hmax
  exact ⟨Y, hy, hle, by simpa [K] using hr⟩

end Matrix.PackingReductionTests
