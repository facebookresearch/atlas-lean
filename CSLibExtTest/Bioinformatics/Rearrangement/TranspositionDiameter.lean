/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.TranspositionDiameter

/-! # Sorting by transpositions: diameter-bound regressions -/

open WantedExt.Biology.ComputationalBiology.TranspositionWanted
open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

-- The theorem on the empty permutation permits no moves.
example : SortingByTranspositionsFeasible ([0, 1], 0) := by
  obtain ⟨m, hm, hb⟩ :=
    exists_sortsWithin_diameter 0 (p := [0, 1]) rfl (by
      unfold WellFormed
      decide +kernel)
  have : m = 0 := by omega
  simpa only [this] using hm

-- The theorem on a singleton also permits no moves.
example : SortingByTranspositionsFeasible ([0, 1, 2], 0) := by
  obtain ⟨m, hm, hb⟩ :=
    exists_sortsWithin_diameter 1 (p := [0, 1, 2]) rfl (by
      unfold WellFormed
      decide +kernel)
  have : m = 0 := by omega
  simpa only [this] using hm

-- At odd length five the diameter bound gives three moves, not the four given by
-- substituting zero odd cycles into the 3/2 approximation bound.
example : SortingByTranspositionsFeasible ([0, 3, 2, 1, 5, 4, 6], 3) := by
  obtain ⟨m, ⟨moves, hlen, hvalid, hsort⟩, hbudget⟩ :=
    exists_sortsWithin_diameter 5 (p := [0, 3, 2, 1, 5, 4, 6]) rfl (by
      unfold WellFormed
      decide +kernel)
  exact ⟨moves, by dsimp at hlen ⊢; omega, hvalid, hsort⟩

-- The theorem accepts the same frame and move model as the existing lower bound.
example (n : ℕ) {p : List ℕ} (hlen : p.length = n + 2) (hp : WellFormed (p, 0)) :
    ∃ m, SortingByTranspositionsFeasible (p, m) ∧ 4 * m ≤ 3 * n :=
  exists_sortsWithin_diameter n hlen hp
