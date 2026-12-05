/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesTwoPiles

/-! # Boundary and option tests for two-pile Princess and the Roses -/

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

private abbrev options (p : Fin 2 → ℕ) : Finset (Fin 2 → ℕ) := (princessRoses p).moves p

-- The empty board and the nonterminal board (2, 0) both have value zero.
example : Equiv (princessRoses ![0, 0]) (nimHeap 0) :=
  princessRoses_two_piles_equiv_nimHeap 0 0 (by decide)

example : options ![0, 0] = ∅ := by decide

example : options ![2, 0] = {![1, 0]} := by decide

-- All three moves from (2, 1) are legal. Their option values are 2, 0, 1, respectively.
example : options ![2, 1] = {![1, 1], ![2, 0], ![1, 0]} := by decide

example : Equiv (princessRoses ![1, 1]) (nimHeap 2) ∧
    Equiv (princessRoses ![2, 0]) (nimHeap 0) ∧ Equiv (princessRoses ![1, 0]) (nimHeap 1) :=
  ⟨princessRoses_two_piles_equiv_nimHeap 1 1 (by decide),
    princessRoses_two_piles_equiv_nimHeap 2 0 (by decide),
    princessRoses_two_piles_equiv_nimHeap 1 0 (by decide)⟩

example : Equiv (princessRoses ![2, 1]) (nimHeap 3) :=
  princessRoses_two_piles_equiv_nimHeap 2 1 (by decide)

-- Both labelled single decrements are legal at a tie: one successor is not sorted.
example : options ![2, 2] = {![1, 2], ![2, 1], ![1, 1]} := by decide
