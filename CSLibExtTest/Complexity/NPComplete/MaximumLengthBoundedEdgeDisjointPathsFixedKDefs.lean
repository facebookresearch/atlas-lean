/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For each fixed bound, the decision problem accepts exactly the encodings of instances that
are well formed and have edge-disjoint paths under that bound. -/
example (K : ℕ) (i : FixedBoundInstance) :
    fixedBoundDec K (bitEncode i) = true ↔
      WellFormed (withBound i K) ∧ EdgeDisjointFeasible (withBound i K) := by
  simp [fixedBoundDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2`, asking for one path from `0` to `2`. -/
private abbrev path : FixedBoundInstance := (3, [(0, 1), (1, 2)], 0, 2, 1)

/-- The path `0, 1, 2` in the graph of `path` under the bound two. -/
private def path02 : (Graph (withBound path 2)).Path ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  ⟨.cons (v := ⟨1, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil),
    by simp [Walk.cons_isPath_iff]⟩

/-- Under the bound two the path instance is well formed. -/
private theorem path_wellFormed : WellFormed (withBound path 2) := by unfold WellFormed; decide

/-- Under the bound two the path `0, 1, 2` witnesses feasibility. -/
private theorem path_feasible : EdgeDisjointFeasible (withBound path 2) :=
  ⟨by decide, by decide, fun _ => path02, fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => by simp [path02]⟩

/-- The path instance is accepted under the bound two. -/
example : fixedBoundDec 2 (bitEncode path) = true := by
  simp [fixedBoundDec, bitDecode_bitEncode, path_wellFormed, path_feasible]

/-- Under the bound one a path from `0` to `2` would be the missing edge `0 - 2`. -/
private theorem path_not_feasible_one : ¬ EdgeDisjointFeasible (withBound path 1) := by
  rintro ⟨hs, ht, P, -, hlen⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hlen ⟨0, by decide⟩) with h | h
  · exact absurd (congrArg Fin.val ((P ⟨0, by decide⟩).val.eq_of_length_eq_zero h)) (by simp)
  · have h' := (P ⟨0, by decide⟩).val.adj_of_length_eq_one h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h'

/-- The fixed bound matters: under the bound one the well-formed path instance is rejected. -/
example : WellFormed (withBound path 1) ∧ fixedBoundDec 1 (bitEncode path) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [fixedBoundDec, bitDecode_bitEncode, path_not_feasible_one]⟩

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

/-- A path between distinct vertices with at most one edge has exactly one edge. -/
private theorem length_eq_one {V : Type} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (p : G.Walk u v) (hp : p.length ≤ 1) : p.length = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h
  · exact absurd (p.eq_of_length_eq_zero h) huv
  · exact h

/-- A single edge `0 - 1`, asking for two paths. -/
private abbrev twoCopies : FixedBoundInstance := (2, [(0, 1)], 0, 1, 2)

/-- Under the bound one both paths would use the only edge, so they are not edge-disjoint. -/
private theorem twoCopies_not_feasible : ¬ EdgeDisjointFeasible (withBound twoCopies 1) := by
  rintro ⟨hs, ht, P, hdis, hlen⟩
  have hne : (⟨0, hs⟩ : Fin 2) ≠ ⟨1, ht⟩ := by simp
  have h0 := length_eq_one hne _ (hlen ⟨0, by decide⟩)
  have heq := walk_eq_of_length_one _ _ h0 (length_eq_one hne _ (hlen ⟨1, by decide⟩))
  obtain ⟨e, he⟩ : ∃ e, e ∈ (P ⟨0, by decide⟩).val.edges := by
    apply List.exists_mem_of_length_pos
    rw [Walk.length_edges, h0]
    decide
  exact hdis _ _ (by decide) e he (heq ▸ he)

/-- The single edge is well formed under the bound one but rejected for two paths. -/
example : WellFormed (withBound twoCopies 1) ∧ fixedBoundDec 1 (bitEncode twoCopies) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [fixedBoundDec, bitDecode_bitEncode, twoCopies_not_feasible]⟩

/-- The edge `0 - 1` listed in both directions, asking for one path. -/
private abbrev reversed : FixedBoundInstance := (2, [(0, 1), (1, 0)], 0, 1, 1)

/-- Under the bound one the doubly listed edge is a feasible path. -/
private theorem reversed_feasible : EdgeDisjointFeasible (withBound reversed 1) :=
  ⟨by decide, by decide,
    fun _ => ⟨.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil, by simp⟩,
    fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => by simp⟩

/-- Listing an edge in both directions makes the instance malformed. -/
private theorem reversed_not_wellFormed : ¬ WellFormed (withBound reversed 1) := by
  unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance `reversed` is rejected under the bound one. -/
example : fixedBoundDec 1 (bitEncode reversed) = false := by
  simp [fixedBoundDec, bitDecode_bitEncode, reversed_not_wellFormed]

/-- Malformed: the fixed bound zero is out of range. -/
example : ¬ WellFormed (withBound path 0) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding, under every fixed bound. -/
example (K : ℕ) : fixedBoundDec K [true] = false := by
  have h : bitDecode (α := FixedBoundInstance) [true] = none := rfl
  simp [fixedBoundDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
