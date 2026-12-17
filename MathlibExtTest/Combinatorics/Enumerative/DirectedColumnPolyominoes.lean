/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DirectedColumnPolyominoes

/-!
# Counting anchored shapes and detecting a gap in a column

The two-column staircase starts its second column above the bottom of the first.
The second example has a predecessor for every non-source cell but a missing middle
cell in the second column. Thus directedness does not suffice for the area count.
-/

namespace MathlibExtTest.DirectedColumnPolyominoes

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

example : Nat.card {S : Finset (ℤ × ℤ) // IsDCCPolyomino S ∧ S.card = 5} = 34 := by
  obtain ⟨e⟩ := dccPolyomino_equiv_avoid_231_3124 5 (by decide)
  rw [Nat.card_congr e, card_avoid_231_3124 5 (by decide)]
  decide

private def staircase : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 1), (1, 2)}

example : IsDCCPolyomino staircase := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨x, y⟩ hc ne
    simp [staircase] at hc ⊢; grind
  · rintro ⟨x, y⟩ hc ⟨x', z⟩ hd he t hyt htz
    simp [staircase] at hc hd ⊢; grind

private def gapped : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)}

example : (∀ c ∈ gapped, c ≠ (0, 0) → (c.1, c.2 - 1) ∈ gapped ∨ (c.1 - 1, c.2) ∈ gapped) ∧
    ¬ IsDCCPolyomino gapped := by
  constructor
  · rintro ⟨x, y⟩ hc ne
    simp [gapped] at hc ⊢; grind
  · intro h
    have gap := h.2.2 (1, 0) (by decide) (1, 2) (by decide) rfl 1 (by decide) (by decide)
    exact (by decide : (1, 1) ∉ gapped) gap

end MathlibExtTest.DirectedColumnPolyominoes
