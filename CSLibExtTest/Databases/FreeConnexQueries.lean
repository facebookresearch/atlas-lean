/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FreeConnexQueries
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tests for free-connex acyclic conjunctive queries

* The path query `Q(x, y) ← R(x, z), S(z, y)` is acyclic and has the head-path `(x, z, y)`.
* The query `Q(x) ← R(x, y)` is free-connex.
* In `Q(x, y) ← R(x, z, y)` the sequence `(x, z, y)` is not a head-path, since its ends appear
  together in an atom.
* A query with no atom is not acyclic.
-/

namespace CSLibExtTest.Databases.FreeConnexQueries

open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.AcyclicSchema (HasJoinTree)

/-- A family of sets indexed by a type with one element has a join tree. -/
private theorem hasJoinTree_of_card_eq_one {N : Type*} [Fintype N] (h : Fintype.card N = 1)
    (sch : N → Finset ℕ) : HasJoinTree sch := by
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp h.le
  refine ⟨⊥, SimpleGraph.IsTree.of_subsingleton, fun i j _ _ k _ => ?_⟩
  rw [Subsingleton.elim k i]
  exact Finset.inter_subset_left

/-- A family of sets indexed by a type with two elements has a join tree: the edge between its
two nodes. -/
private theorem hasJoinTree_of_card_eq_two {N : Type*} [Fintype N] (h : Fintype.card N = 2)
    (r : N) (sch : N → Finset ℕ) : HasJoinTree sch := by
  classical
  refine ⟨SimpleGraph.starGraph r, SimpleGraph.isTree_starGraph r, fun i j p hp k hk => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [SimpleGraph.Walk.nil_iff_support_eq.mp (SimpleGraph.Walk.isPath_iff_nil.mp hp),
      List.mem_singleton] at hk
    subst hk
    exact Finset.inter_subset_left
  · have huniv : ({i, j} : Finset N) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hij, h])
    have hk' : k ∈ ({i, j} : Finset N) := huniv ▸ Finset.mem_univ k
    rcases Finset.mem_insert.mp hk' with rfl | hk'
    · exact Finset.inter_subset_left
    · rw [Finset.mem_singleton.mp hk']
      exact Finset.inter_subset_right

/-- The path query `Q(x, y) ← R(x, z), S(z, y)`, with `x, y, z` the variables `0, 1, 2`. -/
private def pathQuery : Query where
  head := [.var 0, .var 1]
  body := [(0, [.var 0, .var 2]), (1, [.var 2, .var 1])]

example : pathQuery.IsAcyclic :=
  hasJoinTree_of_card_eq_two (by decide) ⟨(0, [.var 0, .var 2]), by decide⟩ _

example : pathQuery.IsHeadPath 0 [2] 1 := by
  unfold Query.IsHeadPath Query.AppearTogether
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> decide

/-- The query `Q(x) ← R(x, y)`, with `x, y` the variables `0, 1`. -/
private def oneAtomQuery : Query where
  head := [.var 0]
  body := [(0, [.var 0, .var 1])]

example : oneAtomQuery.IsFreeConnex :=
  ⟨hasJoinTree_of_card_eq_one (by decide) _, hasJoinTree_of_card_eq_two (by decide) none _⟩

/-- The query `Q(x, y) ← R(x, z, y)`, with `x, y, z` the variables `0, 1, 2`. -/
private def ternaryQuery : Query where
  head := [.var 0, .var 1]
  body := [(0, [.var 0, .var 2, .var 1])]

example : ¬ ternaryQuery.IsHeadPath 0 [2] 1 := by
  intro h
  refine h.2.2.2.2.2 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) ?_
  unfold Query.AppearTogether
  decide

/-- A query with no atom is not acyclic: a tree has at least one node. -/
example : ¬ (⟨[], []⟩ : Query).IsAcyclic := by
  rintro ⟨T, hT, -⟩
  obtain ⟨a⟩ := hT.1.nonempty
  exact absurd a.2 (by simp [Query.atoms])

end CSLibExtTest.Databases.FreeConnexQueries
