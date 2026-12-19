/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.TournamentKings

/-! Kings of concrete finite tables and an infinite tournament without a king. -/

namespace Digraph.TournamentKingTests

open TournamentKings
open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (score)
open MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted (IsTournament)

private def cyclic : Fin 4 → Fin 4 → Bool := fun i j =>
  [(0,3), (1,0), (2,0), (2,1), (3,1), (3,2)].contains (i,j)
private theorem table :
    MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsTournament cyclic := by
  constructor <;> decide

-- Vertices 2 and 3 tie for maximum score. Vertex 0 scores only one but wins
-- against 3, which in turn beats 1 and 2, so 0 is a king as well.
example : kingFinset cyclic = {0, 2, 3} ∧ score cyclic 0 = 1 ∧
    score cyclic 1 = 1 ∧ score cyclic 2 = 2 ∧ score cyclic 3 = 2 := by decide

example : IsKing (Digraph.mk' cyclic) 0 ∧ Covers (Digraph.mk' cyclic) 2 1 ∧
    ¬ReachesInTwo (Digraph.mk' cyclic) 1 2 := by
  have ht := (isTournament_mk'_iff cyclic).mpr table
  have cover : Covers (Digraph.mk' cyclic) 2 1 := by
    constructor
    · decide
    · exact (by decide : ∀ z : Fin 4, cyclic 1 z = true → cyclic 2 z = true)
  exact ⟨(isKing_iff_uncovered ht).mpr ((mem_kingFinset_iff_uncovered table _).mp (by decide)),
    cover, (covers_iff_not_reachesInTwo ht).mp cover⟩

-- In a transitive tournament, 0 beats every rival; no other vertex is a king.
private def ordered (n : ℕ) : Fin n → Fin n → Bool := fun i j => decide (i < j)
example : kingFinset (ordered 4) = {0} := by decide
example : kingFinset (ordered 1) = {0} := by decide
example : kingFinset (ordered 0) = ∅ := by decide

-- Without finiteness the pairwise obstruction still holds, but existence can fail:
-- in the descending orientation of ℕ no vertex reaches its successor.
private def descending : Digraph ℕ := ⟨fun i j => j < i⟩
example : IsTournament descending ∧ ¬ ∃ i, IsKing descending i := by
  constructor
  · exact ⟨fun i => Nat.lt_irrefl i, fun i j h => by change (j < i ↔ ¬ i < j); omega⟩
  · rintro ⟨i, king⟩
    rcases king (i + 1) with eq | arc | ⟨j, first, second⟩
    · omega
    · change i + 1 < i at arc; omega
    · change j < i at first; change i + 1 < j at second; omega

-- The tournament law matters: vertex 0 reaches 1 via 2, but vertex 1 covers 0.
-- The opposite arcs between 1 and 2 are the obstruction to the tournament law.
private def bidirectedPair : Fin 3 → Fin 3 → Bool := fun i j =>
  [(0,2), (1,0), (1,2), (2,1)].contains (i,j)
example : IsKing (Digraph.mk' bidirectedPair) 0 ∧ Covers (Digraph.mk' bidirectedPair) 1 0 := by
  constructor
  · exact (by decide : ∀ j : Fin 3, 0 = j ∨ bidirectedPair 0 j = true ∨
      ∃ k, bidirectedPair 0 k = true ∧ bidirectedPair k j = true)
  · exact ⟨by decide, (by decide : ∀ z : Fin 3, bidirectedPair 0 z = true →
      bidirectedPair 1 z = true)⟩

end Digraph.TournamentKingTests
