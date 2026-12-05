/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ShapleyTwoPlayer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ShapleyTwoPlayer

/-! ### The value `(0, 0)` of `subadditivePair` -/

-- The payoffs `0` are efficient but both players get less than their standalone worth `1`.
example : ∑ i, shapleyFormula subadditivePair i = subadditivePair.charFun Set.univ :=
  shapleyFormula_isEfficient subadditivePair

private theorem singleton_worth (i : Fin 2) : subadditivePair.charFun {i} = 1 := by
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl <;> simp [subadditivePair]

private theorem grand_worth : subadditivePair.charFun Set.univ = 0 := by
  rw [← shapleyFormula_isEfficient subadditivePair, shapleyFormula_subadditivePair]
  simp

example (i : Fin 2) : shapleyFormula subadditivePair i < subadditivePair.charFun {i} := by
  rw [shapleyFormula_subadditivePair, singleton_worth]
  norm_num

-- The general two-player criterion gives the same verdict: `1 + 1 > 0`.
example : ¬ ∀ i, subadditivePair.charFun {i} ≤ shapleyFormula subadditivePair i := by
  rw [shapleyFormula_individuallyRational_fin_two_iff, singleton_worth,
    singleton_worth, grand_worth]
  norm_num

-- The two singleton coalitions each have worth `1`, so their balanced weights give `2 > 0`.
example : (∑ S : Finset (Fin 2),
    (if S.card = 1 then (1 : ℝ) else 0) * subadditivePair.charFun ↑S) = 2 ∧
    subadditivePair.charFun Set.univ = 0 := by
  refine ⟨?_, grand_worth⟩
  have ht (S : Finset (Fin 2)) :
      (if S.card = 1 then (1 : ℝ) else 0) * subadditivePair.charFun ↑S =
        if S.card = 1 then 1 else 0 := by
    split_ifs with h
    · obtain ⟨j, rfl⟩ := card_eq_one.mp h
      rw [coe_singleton, singleton_worth, one_mul]
    · rw [zero_mul]
  have hc : (univ.filter fun S : Finset (Fin 2) => S.card = 1).card = 2 := by decide
  rw [sum_congr rfl fun S _ => ht S, ← sum_filter, sum_const, hc]
  norm_num

-- The empty core directly: `x₀ ≥ 1`, `x₁ ≥ 1` and `x₀ + x₁ = 0` are inconsistent.
example (x : Fin 2 → ℝ) : ¬ IsCoreAllocation subadditivePair x := by
  rintro ⟨hsum, hS⟩
  have h0 := hS {0}
  have h1 := hS {1}
  rw [coe_singleton, singleton_worth] at h0 h1
  rw [Fin.sum_univ_two, grand_worth] at hsum
  simp only [sum_singleton] at h0 h1
  linarith

/-! ### A positive client: two players who only earn together -/

-- Standalone worths `0` and grand worth `1`.
private noncomputable def together : CoopGame (Fin 2) where
  charFun S := by
    classical
    exact if S = Set.univ then 1 else 0
  empty := by
    simp only [Set.empty_ne_univ, ite_false]

private theorem together_singleton (i : Fin 2) : together.charFun {i} = 0 := by
  have hi : ({i} : Set (Fin 2)) ≠ Set.univ := fun h => by
    have h0 := h ▸ Set.mem_univ (0 : Fin 2)
    have h1 := h ▸ Set.mem_univ (1 : Fin 2)
    simp only [Set.mem_singleton_iff] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  simp only [together, hi, ite_false]

private theorem together_univ : together.charFun Set.univ = 1 := by
  simp [together]

-- The surplus `1 − 0 − 0` is nonnegative, so the Shapley value is individually rational.
example : ∀ i, together.charFun {i} ≤ shapleyFormula together i := by
  rw [shapleyFormula_individuallyRational_fin_two_iff, together_singleton, together_singleton,
    together_univ]
  norm_num

-- Each player receives half the surplus.
example (i : Fin 2) : shapleyFormula together i = 1 / 2 := by
  rw [shapleyFormula_fin_two, together_singleton, together_singleton, together_singleton,
    together_univ]
  norm_num
