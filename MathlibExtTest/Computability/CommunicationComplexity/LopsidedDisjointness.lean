/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.LopsidedDisjointness

open MathlibExt.Computability.CommunicationComplexity.LopsidedDisjointness

private def firstRow : LopsidedInput 2 2 :=
  ⟨{(0, 0), (0, 1)}, by decide⟩

-- Alice has two elements in row zero and no element in row one. An element of Bob's
-- discarded row must not cause an intersection; a match in the copied row must survive.
example :
    ∃ send : LopsidedInput 2 2 → (Fin (2 * 2) → Bool),
      ∃ alice : LopsidedInput 2 2 → BlockedInput 2 2,
        ∃ bob : (Fin (2 * 2) → Bool) → BobInput 2 2 → BobInput 2 2,
          Blocked (alice firstRow) (bob (send firstRow) {(1, 0)}) ∧
          ¬ Blocked (alice firstRow) (bob (send firstRow) {(0, 1)}) := by
  obtain ⟨send, alice, bob, h⟩ := reduces_to_blocked 2 2
  refine ⟨send, alice, bob, (h firstRow {(1, 0)}).mp ?_, ?_⟩
  · unfold Lopsided firstRow
    decide
  · intro hmiss
    have hhit : ¬ Lopsided firstRow {(0, 1)} := by
      unfold Lopsided firstRow
      decide
    exact hhit ((h firstRow {(0, 1)}).mpr hmiss)

example : Fintype.card (LopsidedInput 2 2) = 6 ∧
    Fintype.card (BlockedInput 2 2) = 4 ∧ Fintype.card (BobInput 2 2) = 16 := by
  simp only [card_lopsidedInput, card_blockedInput, card_bobInput] <;> decide

-- Zero rows give one empty input for each player, including in the blocked version.
example : Fintype.card (LopsidedInput 0 2) = 1 ∧
    Fintype.card (BlockedInput 0 2) = 1 ∧ Fintype.card (BobInput 0 2) = 1 := by
  simp only [card_lopsidedInput, card_blockedInput, card_bobInput] <;> decide

-- With positive rows but zero columns, only Bob has an input (the empty set).
example : Fintype.card (LopsidedInput 2 0) = 0 ∧
    Fintype.card (BlockedInput 2 0) = 0 ∧ Fintype.card (BobInput 2 0) = 1 := by
  simp only [card_lopsidedInput, card_blockedInput, card_bobInput] <;> decide
