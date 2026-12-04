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

-- The computed value is efficient: it adds up to the grand worth `0`.
example : ∑ i, shapleyFormula subadditivePair i = subadditivePair.charFun Set.univ := by
  rw [shapleyFormula_subadditivePair, subadditivePair_charFun_univ]
  simp

-- Mistake: efficiency is not individual rationality. The value is efficient and both players
-- receive less than they get alone.
example : ¬ ∀ i, subadditivePair.charFun {i} ≤ shapleyFormula subadditivePair i :=
  fun h => absurd (h 0) (not_le.mpr (shapleyFormula_subadditivePair_lt 0))

-- The general two-player criterion gives the same verdict: `1 + 1 > 0`.
example : ¬ ∀ i, subadditivePair.charFun {i} ≤ shapleyFormula subadditivePair i := by
  rw [shapleyFormula_individuallyRational_fin_two_iff, subadditivePair_charFun_singleton,
    subadditivePair_charFun_singleton, subadditivePair_charFun_univ]
  norm_num

-- The empty core directly: `x₀ ≥ 1`, `x₁ ≥ 1` and `x₀ + x₁ = 0` are inconsistent.
example (x : Fin 2 → ℝ) : ¬ IsCoreAllocation subadditivePair x := by
  rintro ⟨hsum, hS⟩
  have h0 := hS {0}
  have h1 := hS {1}
  rw [coe_singleton, subadditivePair_charFun_singleton] at h0 h1
  rw [Fin.sum_univ_two, subadditivePair_charFun_univ] at hsum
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
