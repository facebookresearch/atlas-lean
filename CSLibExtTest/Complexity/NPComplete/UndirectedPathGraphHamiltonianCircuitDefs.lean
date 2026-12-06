/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The path `0 - 1 - 2`. -/
private abbrev path : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2)])

private theorem triangle_graph : Graph triangle = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem top_isHamiltonian : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- A complete graph is an undirected path graph: every vertex gets the one-node path of a
one-node tree. -/
private theorem top_isUndirectedPathGraph :
    IsUndirectedPathGraph (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨1, ⊥, SimpleGraph.IsTree.of_subsingleton, fun _ => {0},
    fun _ => ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, by simp⟩, fun u v huv => ?_⟩
  simp [huv]

/-- The path `0 - 1 - 2` is an undirected path graph: on the two-node tree `0 - 1` the vertices
get the paths `{0}`, `{0, 1}` and `{1}`. -/
private theorem path_isUndirectedPathGraph : IsUndirectedPathGraph (Graph path) := by
  have hT : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  refine ⟨2, ⊤, ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩,
    ![{0}, {0, 1}, {1}], fun v => ?_, fun u v huv => ?_⟩
  · fin_cases v
    · exact ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, by decide⟩
    · exact ⟨0, 1, .cons hT .nil, by simp [SimpleGraph.Walk.cons_isPath_iff], by simp⟩
    · exact ⟨1, 1, .nil, SimpleGraph.Walk.IsPath.nil, by decide⟩
  · show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj u v ↔ _
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert u v
    decide

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    undirectedPathGraphHamiltonianCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [undirectedPathGraphHamiltonianCircuitDec, bitDecode_bitEncode]

/-- The triangle is an undirected path graph with a Hamiltonian cycle: accepted. -/
example : undirectedPathGraphHamiltonianCircuitDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by
    refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ?_⟩
    rw [triangle_graph]
    exact top_isUndirectedPathGraph
  have hf : HamiltonianCycleUndirectedFeasible triangle :=
    ⟨le_rfl, by rw [triangle_graph]; exact top_isHamiltonian⟩
  simp [undirectedPathGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw, hf]

/-- The path is an undirected path graph, but its edge `{0, 1}` is a bridge, so it has no
Hamiltonian cycle: a well-formed no-instance. -/
example : WellFormed path ∧
    undirectedPathGraphHamiltonianCircuitDec (bitEncode path) = false := by
  have hw : WellFormed path :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, path_isUndirectedPathGraph⟩
  have hadj : ∀ u v : Fin 3, (Graph path).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have hf : ¬ HamiltonianCycleUndirectedFeasible path := by
    rintro ⟨-, hH⟩
    refine SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1)) ?_ hH
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨q⟩
    obtain ⟨d, -, h0, h1⟩ := q.exists_boundary_dart {0} rfl (by simp)
    have hd := d.adj
    rw [Set.mem_singleton_iff] at h0
    rw [h0] at hd
    revert hd h1
    generalize d.snd = w
    intro h1 hd
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hadj] at hd
    fin_cases w <;> simp_all
  exact ⟨hw, by simp [undirectedPathGraphHamiltonianCircuitDec, bitDecode_bitEncode, hf]⟩

/-- An instance needs at least one vertex. -/
example : ¬ WellFormed ((0, []) : HamiltonianCycleUndirectedInstance) := fun h =>
  absurd h.1.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : undirectedPathGraphHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [undirectedPathGraphHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit
