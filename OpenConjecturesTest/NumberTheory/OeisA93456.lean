/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA93456.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Set.Finite.Lattice


@[expose] public section

open OpenConjectures.NumberTheory.OeisA93456

example : triangularCompositeProduct 0 = 1 := by decide
example : triangularCompositeProduct 1 = 1 := by decide
example : triangularCompositeProduct 2 = 1 := by decide
example : triangularCompositeProduct 3 = 24 := by decide
example : triangularCompositeProduct 4 = 720 := by decide
example : triangularCompositeProduct 5 = 2520 := by decide
example : ¬ triangularCompositeProduct 4 ∣ triangularCompositeProduct 5 := by decide
example (h : finite_adjacent_composite_product_nondivisibility) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → 1 < n →
      triangularCompositeProduct (n - 1) ∣ triangularCompositeProduct n := by
  have finitely_many : Set.Finite {n : ℕ | 1 < n ∧
      ¬ triangularCompositeProduct (n - 1) ∣ triangularCompositeProduct n} := h
  rcases finitely_many.bddAbove with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn hpos
  by_contra hd
  have bounded : n ≤ N := hN ⟨hpos, hd⟩
  omega

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : finite_adjacent_composite_product_nondivisibility) :
    (Set.Finite {n : ℕ | 1 < n ∧ ¬ triangularCompositeProduct (n - 1) ∣
    triangularCompositeProduct n}) := by
  exact h

example (h :
    (Set.Finite {n : ℕ | 1 < n ∧ ¬ triangularCompositeProduct (n - 1) ∣
    triangularCompositeProduct n})) : finite_adjacent_composite_product_nondivisibility := by
  exact h
