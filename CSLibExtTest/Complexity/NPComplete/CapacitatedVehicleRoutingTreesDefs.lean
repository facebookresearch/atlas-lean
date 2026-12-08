/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTreesDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CapacitatedVehicleRoutingTreesInstance) :
    capacitatedVehicleRoutingTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ CapacitatedVehicleRoutingTreesFeasible i := by
  simp [capacitatedVehicleRoutingTreesDec, bitDecode_bitEncode]

/-- The depot `0` joined to the customer `1` by an edge of length `3`; vertex weights `0` and
`1`, capacity `Q`, cost `1` per vehicle and per unit of distance, bound `B`. -/
private abbrev edge (Q B : ℕ) : CapacitatedVehicleRoutingTreesInstance :=
  (2, [(0, 1, 3)], [0, 1], Q, 1, 1, B)

/-- `edgeLength` reads the listed length in either orientation, and `0` for an unlisted pair;
`weight` reads the weight list. -/
example : edgeLength (edge 1 7) s(0, 1) = 3 ∧ edgeLength (edge 1 7) s(1, 0) = 3 ∧
    edgeLength (edge 1 7) s(0, 0) = 0 ∧ weight (edge 1 7) 0 = 0 ∧
    weight (edge 1 7) 1 = 1 := by
  decide

/-- The graph of the edge instance is the complete graph on two vertices. -/
private theorem edge_graph (Q B : ℕ) : Graph (edge Q B) = ⊤ := by
  ext u v
  simp only [Graph, endpoints, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- The edge instance is well formed: a simple edge list, one weight per vertex, a tree. -/
private theorem edge_wellFormed (Q B : ℕ) : WellFormed (edge Q B) := by
  refine ⟨by unfold endpoints; dsimp only; decide, rfl, ?_⟩
  rw [edge_graph]
  exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩

/-- The tour `0 → 1 → 0`. -/
private def tour (Q B : ℕ) : (Graph (edge Q B)).Walk 0 0 :=
  .cons (v := 1) (by rw [edge_graph]; simp) (.cons (by rw [edge_graph]; simp) .nil)

/-- One vehicle drives the tour `0 → 1 → 0`: cost `1 · 1 + 1 · (3 + 3) = 7`. -/
private theorem edge_feasible : CapacitatedVehicleRoutingTreesFeasible (edge 1 7) := by
  refine ⟨0, rfl, 1, fun _ => tour 1 7, fun _ => 0, fun v => ?_, fun k => ?_, ?_⟩
  · obtain ⟨w, -⟩ := v
    fin_cases w <;> simp [tour]
  · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
    decide
  · simp [tour, edgeLength]

/-- With capacity `0` the customer of weight `1` fits on no vehicle. -/
private theorem edge_infeasible : ¬ CapacitatedVehicleRoutingTreesFeasible (edge 0 99) := by
  rintro ⟨v₀, -, m, C, s, -, hcap, -⟩
  let c : {v : Fin 2 // 0 < weight (edge 0 99) v} := ⟨1, by decide⟩
  have h := hcap (s c)
  have : weight (edge 0 99) c.1 ≤
      ∑ v ∈ Finset.univ.filter (fun v : {v : Fin 2 // 0 < weight (edge 0 99) v} => s v = s c),
        weight (edge 0 99) v.1 :=
    Finset.single_le_sum (f := fun v : {v : Fin 2 // 0 < weight (edge 0 99) v} =>
        weight (edge 0 99) v.1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  change _ ≤ 0 at h
  exact absurd (this.trans h) (by decide)

/-- The decision problem accepts the edge with capacity `1` and bound `7`. -/
example : capacitatedVehicleRoutingTreesDec (bitEncode (edge 1 7)) = true := by
  simp [capacitatedVehicleRoutingTreesDec, bitDecode_bitEncode, edge_wellFormed,
    edge_feasible]

/-- It rejects the well-formed edge with capacity `0`. -/
example : WellFormed (edge 0 99) ∧
    capacitatedVehicleRoutingTreesDec (bitEncode (edge 0 99)) = false :=
  ⟨edge_wellFormed 0 99, by
    simp [capacitatedVehicleRoutingTreesDec, bitDecode_bitEncode, edge_infeasible]⟩

/-- Malformed but feasible: with the weight list empty every weight reads `0`, so no vehicle is
needed and the bound `0` holds; the decision problem rejects the instance only through
`WellFormed`. -/
example : CapacitatedVehicleRoutingTreesFeasible (2, [(0, 1, 3)], [], 0, 1, 1, 0) ∧
    capacitatedVehicleRoutingTreesDec (bitEncode ((2, [(0, 1, 3)], [], 0, 1, 1, 0) :
      CapacitatedVehicleRoutingTreesInstance)) = false := by
  have hw : ¬ WellFormed (2, [(0, 1, 3)], [], 0, 1, 1, 0) :=
    fun h => absurd h.2.1 (by decide)
  refine ⟨⟨0, rfl, 0, fun k => k.elim0, fun v => absurd v.2 (by simp [weight]),
    fun v => absurd v.2 (by simp [weight]), fun k => k.elim0, by simp⟩,
    by simp [capacitatedVehicleRoutingTreesDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: two vertices without an edge do not form a tree. -/
example :
    ¬ WellFormed ((2, [], [0, 1], 1, 1, 1, 9) : CapacitatedVehicleRoutingTreesInstance) := by
  intro h
  obtain ⟨p⟩ := h.2.2.1.preconnected 0 1
  cases p with
  | cons hadj _ => simp [Graph, endpoints, Cslib.Complexity.Karp.edgeGraph] at hadj

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : capacitatedVehicleRoutingTreesDec [true] = false := by
  have h : bitDecode (α := CapacitatedVehicleRoutingTreesInstance) [true] = none := rfl
  simp [capacitatedVehicleRoutingTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
