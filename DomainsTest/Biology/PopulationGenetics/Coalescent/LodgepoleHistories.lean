/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.LodgepoleHistories
import Mathlib.Data.Fin.VecNotation

open Finset
open scoped Nat
open MathlibExt.Biology.PopulationGenetics.CoalescentHistories

-- `λ₂ = ((•, (•, •)), (•, •))` has five leaves, four internal nodes and nine nodes.
example : (lodgepole 2).numLeaves = 5 := by decide
example : (internalAddrs (lodgepole 2)).card = 4 ∧ (nodeAddrs (lodgepole 2)).card = 9 ∧
    (leafAddrs (lodgepole 2)).card = 5 := by decide

-- The vectors `V₃` of Disanto and Rosenberg:
-- `(2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (2, 3, 4)`.
example : lodgepoleVectors 3 =
    {![2, 2, 2], ![2, 2, 3], ![2, 3, 2], ![2, 3, 3], ![2, 3, 4]} := by decide

-- The vector formula gives `h₃ = 8 + 12 + 12 + 18 + 24 = 74`.
example : numMatchingHistories (lodgepole 3) = 74 := by
  rw [numMatchingHistories_lodgepole]; decide

-- The recursion gives `h₄ = 9‼ - (1‼ h₃ + 3‼ h₂ + 5‼ h₁ + 7‼ h₀) = 945 - 239 = 706`
-- (Disanto and Rosenberg, Table 1).
example : numMatchingHistories (lodgepole 4) = 706 := by
  have h3 : numMatchingHistories (lodgepole 3) = 74 := by
    rw [numMatchingHistories_lodgepole]; decide
  have h := numMatchingHistories_lodgepole_add_sum 4
  norm_num [sum_range_succ, Nat.doubleFactorial, numMatchingHistories_lodgepole_zero,
    numMatchingHistories_lodgepole_one, numMatchingHistories_lodgepole_two, h3] at h
  omega

-- Computed from the definition of a matching coalescent history: `λ₁ = (•, (•, •))` has two
-- histories (the cherry node goes to its own branch or to the root branch).
example : numMatchingHistories (lodgepole 1) = 2 := by
  rw [numMatchingHistories, MatchingCoalescentHistory, Nat.card_eq_fintype_card]
  decide

-- The balanced tree `((•, •), (•, •))`: each cherry node goes to its own branch or to the root
-- branch, so it has `2 · 2 = 4` histories.
example : numMatchingHistories (.node () (.node () .nil .nil) (.node () .nil .nil) :
    BinaryTree Unit) = 4 := by
  rw [numMatchingHistories, MatchingCoalescentHistory, Nat.card_eq_fintype_card]
  decide

-- A map sending the cherry node of `λ₁` strictly below itself is not a history: the address
-- `[true, false]` is a leaf, not an ancestor of the cherry node `[true]`.
example : ¬ ∀ x ∈ leafAddrs (lodgepole 1), [true] <+: x → [true, false] <+: x := by decide

-- Caterpillars: `c₃ = 5` histories for four leaves, from the definition and from the theorem.
example : numMatchingHistories (caterpillar 3) = 5 := by
  rw [numMatchingHistories_caterpillar, catalan_three]
example : numMatchingHistories (caterpillar 3) = 5 := by
  rw [numMatchingHistories, MatchingCoalescentHistory, Nat.card_eq_fintype_card]
  decide

-- The lower bound for `n = 3`: `7‼ · (3 - 2) / 3 = 35 ≤ h₃ = 74`.
example : ((2 * 3 + 1)‼ : ℝ) * ((3 : ℝ) - 2) / 3 ≤ numMatchingHistories (lodgepole 3) :=
  le_numMatchingHistories_lodgepole 3 (by norm_num)

-- The upper bound is attained for `n = 0`.
example : numMatchingHistories (lodgepole 0) = (2 * 0 + 1)‼ := by
  rw [numMatchingHistories_lodgepole_zero]; rfl

-- Every tree has a matching history (all internal nodes on the root branch).
example : 1 ≤ numMatchingHistories (caterpillar 5) := one_le_numMatchingHistories _

-- Corollary 2 at `m = 9`.
example : (√((9 : ℝ) - 1) / (4 * √(Real.exp 1))) ^ 9 ≤ historiesRatio 9 :=
  pow_le_historiesRatio 9 (by decide) (by norm_num)
