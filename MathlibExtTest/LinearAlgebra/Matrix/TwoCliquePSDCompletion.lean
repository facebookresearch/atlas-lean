/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TwoCliquePSDCompletion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Rank tests at a singular overlap -/

open Matrix

private abbrev U := Fin 1
private abbrev V := U ⊕ U ⊕ U
private abbrev left : V := Sum.inl 0
private abbrev right : V := Sum.inr (Sum.inr 0)
private abbrev f : U ⊕ U → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
private abbrev g : U ⊕ U → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
private noncomputable abbrev L : Matrix (U ⊕ U) (U ⊕ U) ℝ := gram ℝ f
private noncomputable abbrev R : Matrix (U ⊕ U) (U ⊕ U) ℝ := gram ℝ g

private lemma scalar_gram_rank_le_one {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (gram ℝ v).rank ≤ 1 := by
  have eq : gram ℝ v = vecMulVec v v := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  rw [eq]; exact rank_vecMulVec_le ..

-- For diag(1,0) and diag(0,1), the full matrix can have rank one. In that completion
-- the free corner is necessarily +1 or -1: filling it with zero gives the wrong rank.
example : ∃ M : Matrix V V ℝ, M.PosSemidef ∧ M.rank = 1 ∧ M left right ^ 2 = 1 ∧
    M (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) = 0 := by
  have agree : L.toBlocks₂₂ = R.toBlocks₁₁ := by ext i j; simp [L, R, f, g, toBlocks₂₂, toBlocks₁₁]
  obtain ⟨M, hm, hl, hr, hM⟩ := (isLeast_rank_posSemidef_two_cliques L R
    (posSemidef_gram ℝ _) (posSemidef_gram ℝ _) agree).1
  have hle : M.rank ≤ 1 :=
    hM.trans_le (max_le (scalar_gram_rank_le_one f) (scalar_gram_rank_le_one g))
  have ll : M left left = 1 := by
    simpa [L, f] using congrArg (fun H : Matrix (U ⊕ U) (U ⊕ U) ℝ ↦ H (Sum.inl 0) (Sum.inl 0)) hl
  have rr : M right right = 1 := by
    simpa [R, g, toBlocks₂₂, right] using
      congrArg (fun H : Matrix (U ⊕ U) (U ⊕ U) ℝ ↦ H (Sum.inr 0) (Sum.inr 0)) hr
  have hz : M (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) = 0 := by
    simpa [R, g, toBlocks₂₂, right] using
      congrArg (fun H : Matrix (U ⊕ U) (U ⊕ U) ℝ ↦ H (Sum.inl 0) (Sum.inl 0)) hr
  let e : Fin 2 → V := ![left, right]
  let P := M.submatrix e e
  have det : P.det = 0 := by
    by_contra hn
    have high : P.rank = 2 := by simpa using P.rank_of_det_ne_zero hn
    have low := (M.rank_submatrix_le e e).trans hle
    change P.rank ≤ 1 at low; omega
  have diag : (M.submatrix (fun _ : U ↦ left) (fun _ : U ↦ left)) = 1 := by
    ext i j : 1; change M left left = (1 : Matrix U U ℝ) i j
    rw [ll, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
  have one := M.rank_submatrix_le (fun _ : U ↦ left) (fun _ : U ↦ left)
  rw [diag, rank_one, Fintype.card_fin] at one
  rw [det_fin_two] at det
  change M left left * M right right - M left right * M right left = 0 at det
  rw [ll, rr, hm.isHermitian.isSymm.apply left right] at det
  exact ⟨M, hm, le_antisymm hle one, by nlinarith [det], hz⟩

-- A nonzero singular overlap and unequal ranks. L is diag(1,1,0); R is the Gram
-- matrix of (1,0,3). The two-by-two overlap is diag(1,0) and the attainable rank is two.
example : let d : U ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) ![1, 0]
    let v : Fin 2 ⊕ U → ℝ := Sum.elim ![1, 0] (fun _ ↦ 3)
    ∃ M : Matrix (U ⊕ Fin 2 ⊕ U) (U ⊕ Fin 2 ⊕ U) ℝ, M.PosSemidef ∧
      M.submatrix (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
        (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) = diagonal d ∧
        M.toBlocks₂₂ = gram ℝ v ∧ M.rank = 2 := by
  intro d v
  have hL : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr (by
    rintro (i | j); · norm_num [d]
    fin_cases j <;> norm_num [d])
  have agree : (diagonal d).toBlocks₂₂ = (gram ℝ v).toBlocks₁₁ := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> norm_num [toBlocks₂₂, toBlocks₁₁, diagonal, d, v]
  have h₂ : (diagonal d).rank = 2 := by
    rw [rank_diagonal, Fintype.card_subtype]
    calc
      _ = ∑ i, (if d i ≠ 0 then 1 else 0 : ℕ) :=
        (Finset.sum_boole (R := ℕ) (fun i ↦ d i ≠ 0) Finset.univ).symm
      _ = 2 := by norm_num [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, d]
  have h₁ := scalar_gram_rank_le_one v
  have h := (isLeast_rank_posSemidef_two_cliques _ _ hL (posSemidef_gram ℝ v) agree).1
  rw [h₂, max_eq_left (by omega)] at h; exact h
