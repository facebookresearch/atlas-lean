/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring
  (HarmoniousColoringInstance Graph HarmoniousColoringFeasible IsHarmonious)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HarmoniousColoringInstance) :
    harmoniousColoringTreesDec (bitEncode i) = true ↔ WellFormed i ∧
        HarmoniousColoringFeasible i := by
  simp [harmoniousColoringTreesDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HarmoniousColoringInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- One edge with `K` colors. -/
private abbrev edge (K : ℕ) : HarmoniousColoringInstance := (2, [(0, 1)], K)

/-- The single edge is a tree: connected, and acyclic with two vertices. -/
private theorem edge_isTree_zero : (Graph (edge 0)).IsTree := by
  have h01 : (Graph (edge 0)).Adj 0 1 := (graph_adj _ _ _).2 (by decide)
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, ⟨0⟩⟩,
    SimpleGraph.IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_fintype_card]; simp)⟩
  fin_cases u <;> fin_cases v
  · exact .refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact .refl _

/-- The graph of the edge does not depend on the number of colors. -/
private theorem edge_isTree (K : ℕ) : (Graph (edge K)).IsTree := edge_isTree_zero

/-- The edge with two colors is a harmoniously colored tree: the decision problem accepts. -/
example : harmoniousColoringTreesDec (bitEncode (edge 2)) = true := by
  let : DecidableRel (Graph (edge 2)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (edge 2) u v).symm
  have hw : WellFormed (edge 2) :=
    ⟨by unfold HarmoniousColoring.WellFormed; decide, edge_isTree 2⟩
  have hf : HarmoniousColoringFeasible (edge 2) :=
    ⟨SimpleGraph.Coloring.mk id fun h => h.ne, by unfold IsHarmonious; decide⟩
  simp [harmoniousColoringTreesDec, bitDecode_bitEncode, hw, hf]

/-- One color cannot properly color an edge: the decision problem rejects `K = 1`. -/
example : WellFormed (edge 1) ∧ harmoniousColoringTreesDec (bitEncode (edge 1)) = false := by
  have hf : ¬ HarmoniousColoringFeasible (edge 1) := fun ⟨c, _⟩ =>
    c.valid ((graph_adj _ 0 1).2 (by decide)) (Subsingleton.elim _ _)
  exact ⟨⟨by unfold HarmoniousColoring.WellFormed; decide, edge_isTree 1⟩,
    by simp [harmoniousColoringTreesDec, bitDecode_bitEncode, hf]⟩

/-- The triangle with three colors. -/
private abbrev triangle : HarmoniousColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The triangle is harmoniously colored by three distinct colors, but its cycle `0, 1, 2, 0` makes
it no tree: the decision problem rejects it. -/
example : HarmoniousColoringFeasible triangle ∧
    harmoniousColoringTreesDec (bitEncode triangle) = false := by
  let : DecidableRel (Graph triangle).Adj := fun u v =>
    decidable_of_iff _ (graph_adj triangle u v).symm
  have a : ∀ u v : Fin 3, ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] ∨
      ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] → u ≠ v → (Graph triangle).Adj u v :=
    fun u v h hne => (graph_adj _ _ _).2 ⟨hne, h⟩
  have hw : ¬ WellFormed triangle := by
    rintro ⟨-, ht⟩
    refine ht.isAcyclic (.cons (a 0 1 (by decide) (by decide)) (.cons (a 1 2 (by decide)
      (by decide)) (.cons (a 2 0 (by decide) (by decide)) .nil))) ?_
    rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  exact ⟨⟨SimpleGraph.Coloring.mk id fun h => h.ne, by unfold IsHarmonious; decide⟩,
    by simp [harmoniousColoringTreesDec, bitDecode_bitEncode, hw]⟩

/-- Two isolated vertices with one color are harmoniously colored, but they are not connected, so
not a tree: the decision problem rejects them. -/
example : HarmoniousColoringFeasible ((2, [], 1) : HarmoniousColoringInstance) ∧
    harmoniousColoringTreesDec (bitEncode ((2, [], 1) : HarmoniousColoringInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], 1) : HarmoniousColoringInstance) := by
    rintro ⟨-, ht⟩
    obtain ⟨p⟩ := ht.connected.preconnected 0 1
    cases p with
    | cons h _ => simp [graph_adj] at h
  refine ⟨⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => by simp [graph_adj] at h,
    fun u v x y h => by simp [graph_adj] at h⟩, by simp [harmoniousColoringTreesDec,
        bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : harmoniousColoringTreesDec [true] = false := by
  have h : bitDecode (α := HarmoniousColoringInstance) [true] = none := rfl
  simp [harmoniousColoringTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees
