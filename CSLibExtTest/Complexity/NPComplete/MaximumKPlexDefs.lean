/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumKPlexDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For a fixed `k`, the decision problem accepts an encoded instance exactly when it is well
formed and feasible. -/
private theorem dec_bitEncode (k : ℕ) (i : MaximumKPlexInstance) :
    maximumKPlexDec k (bitEncode i) = true ↔ WellFormed i ∧ MaximumKPlexFeasible k i := by
  simp [maximumKPlexDec, bitDecode_bitEncode]

/-- The edge `0 - 1`, asking for two vertices. -/
private abbrev edge : MaximumKPlexInstance := (2, [(0, 1)], 2)

/-- Two isolated vertices, asking for two vertices. -/
private abbrev two : MaximumKPlexInstance := (2, [], 2)

/-- With `k = 1` both ends of an edge form a 1-plex: each has the other as a neighbour. -/
private theorem edge_feasible : MaximumKPlexFeasible 1 edge := by
  classical
  refine ⟨Finset.univ, by simp, fun v _ => ?_⟩
  have : (Finset.univ.filter fun u => (Graph edge).Adj v u).Nonempty := by
    fin_cases v
    · exact ⟨1, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
    · exact ⟨0, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩
  exact le_trans (by simp) (Finset.card_pos.2 this)

/-- With `k = 1` two isolated vertices are no 1-plex: vertex `0` has no neighbour. -/
private theorem two_not_feasible : ¬ MaximumKPlexFeasible 1 two := by
  classical
  rintro ⟨S, hS, hplex⟩
  have hS2 : S = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hS)
  subst hS2
  have h := hplex 0 (Finset.mem_univ _)
  have : (Finset.univ.filter fun u => (Graph two).Adj 0 u) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun u _ => by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [this] at h
  simp at h

/-- With `k = 2`, two isolated vertices form a 2-plex: each needs `2 - 2 = 0` neighbours. -/
example : MaximumKPlexFeasible 2 two := ⟨Finset.univ, by simp, fun v _ => by simp⟩

/-- The decision problem with `k = 1` accepts the edge. -/
example : maximumKPlexDec 1 (bitEncode edge) = true :=
  (dec_bitEncode _ _).2 ⟨by unfold WellFormed; decide, edge_feasible⟩

/-- With `k = 1` it rejects two isolated vertices, a well-formed instance. -/
example : WellFormed two ∧ maximumKPlexDec 1 (bitEncode two) = false :=
  ⟨by unfold WellFormed; decide, by simp [maximumKPlexDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a malformed feasible instance: with size `0` the empty set is a 1-plex, and only
the requirement `0 < c` rejects it. -/
example : MaximumKPlexFeasible 1 ((2, [], 0) : MaximumKPlexInstance) ∧
    maximumKPlexDec 1 (bitEncode ((2, [], 0) : MaximumKPlexInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], 0) : MaximumKPlexInstance) := by unfold WellFormed; decide
  exact ⟨⟨∅, by simp, by simp [IsKPlex]⟩, by simp [maximumKPlexDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : MaximumKPlexInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumKPlexDec 2 [true] = false := by
  have h : bitDecode (α := MaximumKPlexInstance) [true] = none := rfl
  simp [maximumKPlexDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumKPlex
