/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EptChordalGraphRecognitionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MetaMathlibExt.Complexity.NPComplete.EptChordalGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EptGraphRecognition

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EptGraphRecognitionInstance) :
    eptChordalGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ EptChordalGraphRecognitionFeasible i := by
  simp [eptChordalGraphRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- The edge list `[(0, 1)]` on two vertices is the path graph, a tree. -/
private theorem arc_isTree : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree := by
  have h : Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = SimpleGraph.pathGraph 2 := by
    ext u v
    rw [adj_iff, SimpleGraph.pathGraph_adj]
    revert u v
    decide
  rw [h]
  exact SimpleGraph.isTree_pathGraph_add_one 1

/-- The edge `0 - 1` is EPT: both vertices take the one edge of the host tree `0 - 1`. -/
private theorem edge_ept : EptGraphRecognitionFeasible (2, [(0, 1)]) := by
  have h01 : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj 0 1 := (adj_iff _ _ _).2 (by decide)
  refine ⟨2, _, fun _ => 0, fun _ => 1, fun _ => h01.toWalk,
    arc_isTree, fun _ => h01.isPath_toWalk, fun u v huv => iff_of_true ?_ ⟨s(0, 1), by simp,
        by simp⟩⟩
  change (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj u v
  rw [adj_iff]
  revert huv
  revert u v
  decide

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : EptGraphRecognitionInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- On two vertices there is no induced cycle of length at least `4`: it would need four
distinct vertices. -/
private theorem edge_chordal : EptChordalGraphRecognitionFeasible (2, [(0, 1)]) := by
  refine ⟨fun k hk => ?_, edge_ept⟩
  rintro ⟨e⟩
  have := Fintype.card_le_of_injective e e.injective
  simp at this
  omega

/-- The 4-cycle is an induced cycle of itself, so it is not chordal. -/
private theorem c4_infeasible : ¬ EptChordalGraphRecognitionFeasible c4 := by
  rintro ⟨h, -⟩
  refine h 4 le_rfl ⟨⟨⟨id, fun _ _ h => h⟩, fun {a b} => ?_⟩⟩
  change (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (3, 0)]).Adj a b ↔ _
  rw [adj_iff, SimpleGraph.cycleGraph_adj]
  revert a b
  decide

/-- The decision problem accepts the encoding of the edge `0 - 1`. -/
example : eptChordalGraphRecognitionDec
    (bitEncode ((2, [(0, 1)]) : EptGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : EptGraphRecognitionInstance) := by
    unfold WellFormed; decide
  simp [eptChordalGraphRecognitionDec, bitDecode_bitEncode, hw, edge_chordal]

/-- It rejects the encoding of the well-formed 4-cycle. -/
example : WellFormed c4 ∧ eptChordalGraphRecognitionDec (bitEncode c4) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [eptChordalGraphRecognitionDec, bitDecode_bitEncode, c4_infeasible]

/-- Malformed: an edge listed in both orientations. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : EptGraphRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : eptChordalGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := EptGraphRecognitionInstance) [true] = none := rfl
  simp [eptChordalGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.EptChordalGraphRecognition
