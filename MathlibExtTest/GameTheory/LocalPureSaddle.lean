/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalPureSaddle
import Mathlib.Tactic

/-!
**Ties, degenerate rectangles and the false whole-game converse.**
One three-by-four array has four tied pure saddles. A different three-by-two array has
two pure saddles in its last row, but deleting that row leaves a two-by-two array with
none. A singleton column still has a pure saddle even though no two columns can be chosen.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.2, p. 50, poses the local-to-global question;
the matrices and boundary and converse checks here are independent examples. -/

namespace MathlibExtTest.GameTheory.LocalPureSaddle

open MathlibExt.GameTheory.LocalPureSaddle Finset

private def tied : Fin 3 → Fin 4 → ℤ := ![![1, 2, 1, 2], ![1, 2, 1, 3], ![0, 1, 0, 2]]

example : search tied univ univ (by decide) (by decide) =
    ({0, 1} : Finset (Fin 3)) ×ˢ ({0, 2} : Finset (Fin 4)) := by decide

-- Every local rectangle in the tied example actually meets the hypothesis.
example : ∀ a b : Fin 3, a ≠ b → ∀ c d : Fin 4, c ≠ d → ∃ i j, Pure tied {a, b} {c, d} i j := by
  have h : ∀ a b : Fin 3, ∀ c d : Fin 4,
      (search tied {a, b} {c, d} (by simp) (by simp)).Nonempty := by decide
  intro a b _ c d _
  obtain ⟨⟨i, j⟩, mem⟩ := h a b c d
  exact ⟨i, j, (mem_search_iff tied _ _ _ _).mp mem⟩

private def extraRow : Fin 3 → Fin 2 → ℤ := ![![0, 1], ![1, 0], ![2, 2]]

example : (∃ i j, Pure extraRow univ univ i j) ∧
    ¬ ∃ i j, Pure extraRow ({0, 1} : Finset (Fin 3)) univ i j := by
  constructor
  · exact ⟨2, 0, (mem_search_iff extraRow (by decide) (by decide) 2 0).mp (by decide)⟩
  · rintro ⟨i, j, saddle⟩
    have h := (mem_search_iff extraRow (by decide) (by decide) i j).mpr saddle
    rw [show search extraRow {0, 1} univ (by decide) (by decide) = ∅ by decide] at h
    exact notMem_empty _ h

example : search extraRow univ {0} (by decide) (by decide) = {(2, 0)} ∧
    search extraRow {1} univ (by decide) (by decide) = {(1, 1)} := by decide

example (i : Fin 3) (j : Fin 2) : ¬ Pure extraRow ∅ univ i j := fun h => notMem_empty _ h.1

end MathlibExtTest.GameTheory.LocalPureSaddle
