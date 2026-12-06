/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For each fixed length, the decision problem accepts exactly the encodings of instances that
are well formed and feasible at that length. -/
example (K : ℕ) (i : FixedLengthInstance) :
    fixedLengthDec K (bitEncode i) = true ↔
      WellFormed (withLength i K) ∧ MaximumFixedLengthDisjointPathsFeasible (withLength i K) := by
  simp [fixedLengthDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2`, asking for one path from `0` to `2`. -/
private abbrev path : FixedLengthInstance := (3, [(0, 1), (1, 2)], 0, 2, 1)

/-- The walk `0, 1, 2` in the graph of `path` at length two. -/
private def path02 : (Graph (withLength path 2)).Walk ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  .cons (v := ⟨1, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil)

/-- At length two the path instance is well formed. -/
private theorem path_wellFormed : WellFormed (withLength path 2) := by unfold WellFormed; decide

/-- At length two the walk `0, 1, 2` witnesses feasibility. -/
private theorem path_feasible : MaximumFixedLengthDisjointPathsFeasible (withLength path 2) :=
  ⟨by decide, by decide, fun _ => path02, fun a b _ => Subsingleton.elim a b,
    fun _ => ⟨by simp [path02, Walk.cons_isPath_iff], by simp [path02]⟩,
    fun a b h => (h (Subsingleton.elim a b)).elim⟩

/-- The path instance is accepted at length two. -/
example : fixedLengthDec 2 (bitEncode path) = true := by
  simp [fixedLengthDec, bitDecode_bitEncode, path_wellFormed, path_feasible]

/-- At length one the path instance is still well formed. -/
private theorem path_wellFormed_one : WellFormed (withLength path 1) := by
  unfold WellFormed; decide

/-- At length one a path from `0` to `2` would be an edge `0 - 2`, which is missing. -/
private theorem path_not_feasible_one :
    ¬ MaximumFixedLengthDisjointPathsFeasible (withLength path 1) := by
  rintro ⟨hs, ht, P, -, hP, -⟩
  have h := (P ⟨0, by decide⟩).adj_of_length_eq_one (hP _).2
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The fixed length matters: the same encoding is rejected at length one. -/
example : fixedLengthDec 1 (bitEncode path) = false := by
  simp [fixedLengthDec, bitDecode_bitEncode, path_not_feasible_one]

/-- A single edge `0 - 1`, asking for one path from `0` to `1`. -/
private abbrev edge : FixedLengthInstance := (2, [(0, 1)], 0, 1, 1)

/-- At length two the single edge is well formed. -/
private theorem edge_wellFormed_two : WellFormed (withLength edge 2) := by
  unfold WellFormed; decide

/-- Two vertices carry no path with two edges. -/
private theorem edge_not_feasible_two :
    ¬ MaximumFixedLengthDisjointPathsFeasible (withLength edge 2) := by
  rintro ⟨hs, ht, P, -, hP, -⟩
  have h := (hP ⟨0, by decide⟩).1.length_lt
  rw [(hP _).2] at h
  simp at h

/-- The single edge is rejected at length two although it is well formed. -/
example : fixedLengthDec 2 (bitEncode edge) = false := by
  simp [fixedLengthDec, bitDecode_bitEncode, edge_not_feasible_two]

/-- The edge `0 - 1` listed in both directions, asking for one path from `0` to `1`. -/
private abbrev reversed : FixedLengthInstance := (2, [(0, 1), (1, 0)], 0, 1, 1)

/-- At length one the doubly listed edge is a feasible path. -/
private theorem reversed_feasible :
    MaximumFixedLengthDisjointPathsFeasible (withLength reversed 1) :=
  ⟨by decide, by decide,
    fun _ => .cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil,
    fun a b _ => Subsingleton.elim a b, fun _ => ⟨by simp, by simp⟩,
    fun a b h => (h (Subsingleton.elim a b)).elim⟩

/-- Listing an edge in both directions makes the instance malformed. -/
private theorem reversed_not_wellFormed : ¬ WellFormed (withLength reversed 1) := by
  unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance `reversed` is rejected at length one. -/
example : fixedLengthDec 1 (bitEncode reversed) = false := by
  simp [fixedLengthDec, bitDecode_bitEncode, reversed_not_wellFormed]

/-- Malformed: the fixed length zero is out of range. -/
example : ¬ WellFormed (withLength edge 0) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding, at every fixed length. -/
example (K : ℕ) : fixedLengthDec K [true] = false := by
  have h : bitDecode (α := FixedLengthInstance) [true] = none := rfl
  simp [fixedLengthDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK
