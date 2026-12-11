/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GaltonWatsonPatternZeroOne

/-! # Checks for offspring words, complete fringe subtrees, and child order -/

@[expose] public section

namespace GaltonWatsonPattern

open List

-- A cherry has a unary edge as a subgraph, but not as a complete two-vertex fringe subtree.
example : IsTreeWord [2, 0, 0] ∧ IsTreeWord [1, 0] ∧ ¬ ([1, 0] <:+: [2, 0, 0]) := by
  unfold IsTreeWord balance
  decide

-- Merely summing to n-1 is insufficient: the first leaf exhausts the exploration too early.
example : balance [0, 2, 0] = -1 ∧ ¬ IsTreeWord [0, 2, 0] := by
  unfold IsTreeWord balance
  decide

-- Reuse a labelled binary tree. The complete cherry below its right child starts at position 2.
example : binaryDegrees (.node (.leaf 8) (.node (.leaf 3) (.leaf 5))) = [2, 0, 2, 0, 0] := rfl

example : Occurs (wordGraph [2, 0, 0]) [2, 0, 2, 0, 0] := by
  refine ⟨[2, 0, 0], ?_, ⟨SimpleGraph.Iso.refl⟩, [2, 0], [], rfl⟩
  unfold IsTreeWord balance
  decide

-- In the cherry the root is joined to both leaves, which are not joined to each other.
example : ∀ i j : Fin 3, (wordGraph [2, 0, 0]).Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  simp only [wordGraph, SimpleGraph.fromRel_adj, reaches, balance]
  decide

-- Rerooting matters: the path rooted at an endpoint matches a cherry rooted at its center.
example : Occurs (wordGraph [1, 1, 0]) [2, 0, 0] := by
  refine ⟨[2, 0, 0], ?_, ⟨{ toEquiv := Equiv.swap (0 : Fin 3) 1, map_rel_iff' := ?_ }⟩,
    [], [], rfl⟩
  · unfold IsTreeWord balance
    decide
  · change ∀ {i j : Fin 3}, (wordGraph [2, 0, 0]).Adj (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) ↔
      (wordGraph [1, 1, 0]).Adj i j
    simp only [wordGraph, SimpleGraph.fromRel_adj, reaches, balance]
    decide

-- Every rooting of the two-vertex pattern has a unary vertex, not merely the displayed rooting.
example (p : PMF ℕ) (h : p 1 = 0) (n : ℕ) :
    occurrenceProbability p (wordGraph [1, 0]) n = 0 := by
  apply occurrenceProbability_eq_zero
  rintro ⟨w, hw, ⟨e⟩, hs⟩
  have hlen : w.length = 2 := by simpa using (Fintype.card_congr e.toEquiv).symm
  obtain ⟨a, b, rfl⟩ : ∃ a b, w = [a, b] := by
    cases w with
    | nil => simp at hlen
    | cons a w => cases w with
      | nil => simp at hlen
      | cons b w => exact ⟨a, b, by simp_all⟩
  have hsum := hw.1
  have hp : 0 ≤ balance [a] := hw.2 ⟨1, by simp⟩
  simp [balance] at hsum hp
  have ha : a = 1 := by omega
  exact hs 1 (by simp [ha]) h

-- The ordered atoms for the two five-vertex binary shapes have the same probability.
example (p : PMF ℕ) : wordWeight p [2, 0, 2, 0, 0] = wordWeight p [2, 2, 0, 0, 0] := by
  simp [wordWeight, mul_left_comm, mul_comm]

end GaltonWatsonPattern
