/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Nimble
import Mathlib.Tactic

/-!
**A winning transfer onto an occupied slot.**
With seven slots, two coins at index two and one each at indices three and six give nimber
five. Moving the coin at six onto three is legal and leaves a zero nimber. Other checks
cover a nonterminal zero position and a row with no slots.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.3, p. 32, supplies the rules and asks for
losing positions; these examples and exact values are verified here. -/

namespace MathlibExtTest.GameTheory.Nimble

open MathlibExt.GameTheory.Nimble MetaMathlibExt.SpragueGrundy Multiset

private abbrev board : Multiset (Fin 7) := {2, 2, 3, 6}
private abbrev paired : Multiset (Fin 7) := {2, 2, 3, 3}

example : MetaMathlibExt.SpragueGrundy.Equiv (game board) (nimHeap 5) := by
  have h : oddXor board = 5 := by decide
  rw [← h]; exact nimber_eq_oddXor board

example : paired ∈ (game board).moves board ∧ IsP (game paired) paired :=
  ⟨by decide, (losing_iff paired).mpr (by decide)⟩

example : let s : Multiset (Fin 4) := {1, 2, 3}
    IsP (game s) s ∧ (game s).moves s ≠ ∅ := by
  exact ⟨(losing_iff _).mpr (by decide), by decide⟩

example : let s := (0 : Multiset (Fin 0))
    (game s).moves s = ∅ ∧ IsP (game s) s := by
  exact ⟨by decide, (losing_iff _).mpr (by decide)⟩

end MathlibExtTest.GameTheory.Nimble
