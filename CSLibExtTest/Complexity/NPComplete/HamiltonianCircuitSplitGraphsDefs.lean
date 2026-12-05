/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open DominatingSetSplitGraphs (IsSplitGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitSplitGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianCycleUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The triangle is a complete graph. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A copy of the cycle graph visits every vertex of the complete graph on `Fin 3` once. -/
private theorem top_isHamiltonian_3 : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The triangle has the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle :=
  ⟨le_rfl, triangle_graph ▸ top_isHamiltonian_3⟩

/-- The path `0 - 1 - 2`. -/
private abbrev path : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2)])

/-- The edge `{0, 1}` of the path is a bridge, so the path has no Hamiltonian cycle. -/
private theorem path_not_feasible : ¬ HamiltonianCycleUndirectedFeasible path := by
  rintro ⟨-, h⟩
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1)) _ h
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := d.adj
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hd
  revert hd h1
  generalize d.snd = w
  intro h1 hd
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, graph_adj] at hd
  fin_cases w <;> simp_all

/-- The triangle is a clique, hence a split graph, and has a Hamiltonian cycle: the decision
problem accepts. -/
example : hamiltonianCircuitSplitGraphsDec (bitEncode triangle) = true := by
  have hs : IsSplitGraph (Graph triangle) := by
    refine ⟨Finset.univ, ?_, by simp⟩
    rw [triangle_graph]
    exact fun x _ y _ h => (SimpleGraph.top_adj x y).2 h
  have hw : WellFormed triangle :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, hs⟩
  simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- The path splits into the clique `{0, 1}` and the independent vertex `2`, but it has no
Hamiltonian cycle: the decision problem rejects. -/
example : WellFormed path ∧ hamiltonianCircuitSplitGraphsDec (bitEncode path) = false := by
  have hs : IsSplitGraph (Graph path) := by
    refine ⟨{0, 1}, fun x hx y hy h => ?_, fun x hx y hy h => ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rw [graph_adj]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hx hy
      fin_cases x <;> fin_cases y <;> simp_all
  exact ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, hs⟩,
    by simp [hamiltonianCircuitSplitGraphsDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The square is its own Hamiltonian cycle. -/
private theorem square_isHamiltonian : (Graph square).IsHamiltonian := by
  have a : ∀ u v : Fin 4, (u, v) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)] → (Graph square).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  refine fun _ => ⟨0,
      (.cons (a 0 1 (by simp)) (.cons (a 1 2 (by simp)) (.cons (a 2 3 (by simp))
          (.cons (a 3 0 (by simp)) .nil)))), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

/-- Adjacency in the square is decidable through its edge list. -/
private instance : DecidableRel (Graph square).Adj := fun u v =>
  decidable_of_iff _ (graph_adj square u v).symm

/-- The square is Hamiltonian and well formed, but no clique leaves an independent remainder: it is
not a split graph, and the decision problem rejects it. -/
example : HamiltonianCycleUndirected.WellFormed square ∧ HamiltonianCycleUndirectedFeasible square ∧
    hamiltonianCircuitSplitGraphsDec (bitEncode square) = false := by
  have hs : ¬ IsSplitGraph (Graph square) := by
    rintro ⟨C, hC, hI⟩
    revert C
    decide
  have hw : ¬ WellFormed square := fun h => hs h.2
  exact ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
    ⟨by decide, square_isHamiltonian⟩, by simp [hamiltonianCircuitSplitGraphsDec,
        bitDecode_bitEncode, hw]⟩

/-- An endpoint outside the vertex range is malformed for the underlying instance. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 3)]) : HamiltonianCycleUndirectedInstance) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCircuitSplitGraphsDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitSplitGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphs
