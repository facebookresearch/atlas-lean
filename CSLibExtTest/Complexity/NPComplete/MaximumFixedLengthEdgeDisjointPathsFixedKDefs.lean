/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedKDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedK

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For each fixed length, the decision problem accepts exactly the encodings of instances that
are well formed and have edge-disjoint paths of that length. -/
example (K : ℕ) (i : FixedLengthInstance) :
    fixedLengthDec K (bitEncode i) = true ↔
      WellFormed (withLength i K) ∧ EdgeDisjointFeasible (withLength i K) := by
  simp [fixedLengthDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2`, asking for one path from `0` to `2`. -/
private abbrev path : FixedLengthInstance := (3, [(0, 1), (1, 2)], 0, 2, 1)

/-- The path `0, 1, 2` in the graph of `path` at length two. -/
private def path02 : (Graph (withLength path 2)).Path ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  ⟨.cons (v := ⟨1, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil),
    by simp [Walk.cons_isPath_iff]⟩

/-- At length two the path instance is well formed. -/
private theorem path_wellFormed : WellFormed (withLength path 2) := by unfold WellFormed; decide

/-- At length two the path `0, 1, 2` witnesses feasibility. -/
private theorem path_feasible : EdgeDisjointFeasible (withLength path 2) :=
  ⟨by decide, by decide, fun _ => path02, fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => by simp [path02]⟩

/-- The path instance is accepted at length two. -/
example : fixedLengthDec 2 (bitEncode path) = true := by
  simp [fixedLengthDec, bitDecode_bitEncode, path_wellFormed, path_feasible]

/-- Two walks of length one between the same vertices are equal. -/
private theorem walk_eq_of_length_one {V : Type} {G : SimpleGraph V} {u v : V}
    (p q : G.Walk u v) (hp : p.length = 1) (hq : q.length = 1) : p = q := by
  cases p with
  | nil => simp at hp
  | cons h p' =>
    cases q with
    | nil => simp at hq
    | cons h' q' =>
      cases p' with
      | nil =>
        cases q' with
        | nil => rfl
        | cons _ _ => simp at hq
      | cons _ _ => simp at hp

/-- A single edge `0 - 1`, asking for two paths from `0` to `1`. -/
private abbrev twoCopies : FixedLengthInstance := (2, [(0, 1)], 0, 1, 2)

/-- At length one the single edge with two paths is well formed. -/
private theorem twoCopies_wellFormed : WellFormed (withLength twoCopies 1) := by
  unfold WellFormed; decide

/-- Both paths would use the only edge, so they are not edge-disjoint. -/
private theorem twoCopies_not_feasible : ¬ EdgeDisjointFeasible (withLength twoCopies 1) := by
  rintro ⟨hs, ht, P, hdis, hlen⟩
  have h0 := hlen ⟨0, by decide⟩
  have heq := walk_eq_of_length_one _ _ h0 (hlen ⟨1, by decide⟩)
  obtain ⟨e, he⟩ : ∃ e, e ∈ (P ⟨0, by decide⟩).val.edges := by
    apply List.exists_mem_of_length_pos
    rw [Walk.length_edges, h0]
    decide
  exact hdis _ _ (by decide) e he (heq ▸ he)

/-- The single edge is rejected for two paths although it is well formed. -/
example : fixedLengthDec 1 (bitEncode twoCopies) = false := by
  simp [fixedLengthDec, bitDecode_bitEncode, twoCopies_not_feasible]

/-- The edge `0 - 1` listed in both directions, asking for one path from `0` to `1`. -/
private abbrev reversed : FixedLengthInstance := (2, [(0, 1), (1, 0)], 0, 1, 1)

/-- At length one the doubly listed edge is a feasible path. -/
private theorem reversed_feasible : EdgeDisjointFeasible (withLength reversed 1) :=
  ⟨by decide, by decide,
    fun _ => ⟨.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil, by simp⟩,
    fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => by simp⟩

/-- Listing an edge in both directions makes the instance malformed. -/
private theorem reversed_not_wellFormed : ¬ WellFormed (withLength reversed 1) := by
  unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance `reversed` is rejected at length one. -/
example : fixedLengthDec 1 (bitEncode reversed) = false := by
  simp [fixedLengthDec, bitDecode_bitEncode, reversed_not_wellFormed]

/-- Malformed: the fixed length zero is out of range. -/
example : ¬ WellFormed (withLength path 0) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding, at every fixed length. -/
example (K : ℕ) : fixedLengthDec K [true] = false := by
  have h : bitDecode (α := FixedLengthInstance) [true] = none := rfl
  simp [fixedLengthDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedK
