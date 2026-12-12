/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitDefs
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SimpleGraph

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    chordalBipartiteHamiltonianCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [chordalBipartiteHamiltonianCircuitDec, bitDecode_bitEncode]

/-- The square `0, 1, 2, 3`. -/
private abbrev square : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The hexagon `0, 1, …, 5`. -/
private abbrev hexagon : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])

/-- The path `0 — 1 — 2`. -/
private abbrev path : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2)])

/-- The triangle `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The square's graph is the cycle graph on four vertices. -/
private theorem square_graph : Graph square = cycleGraph 4 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The hexagon's graph is the cycle graph on six vertices. -/
private theorem hexagon_graph : Graph hexagon = cycleGraph 6 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, cycleGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- An even cycle is bipartite: color each vertex by its parity. -/
private theorem cycle_isBipartite (k : ℕ)
    (key : ∀ u v : Fin (k + 2), (u - v = 1 ∨ v - u = 1) → u.1 % 2 ≠ v.1 % 2) :
    (cycleGraph (k + 2)).IsBipartite :=
  ⟨Coloring.mk (fun v => (⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) fun {u v} h hc =>
    key u v (cycleGraph_adj.mp h) (congrArg Fin.val hc)⟩

/-- On fewer than six vertices no induced cycle of length six or more fits. -/
private theorem no_long_induced_cycle {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n < 6) :
    ∀ k, 6 ≤ k → ¬ (cycleGraph k).IsIndContained G := by
  rintro k hk ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The square is well formed: a bipartite graph with no long induced cycle. -/
private theorem square_wellFormed : WellFormed square :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
    square_graph ▸ cycle_isBipartite 2 (by decide),
    no_long_induced_cycle _ (by decide)⟩

/-- The square is a Hamiltonian cycle. -/
private theorem square_feasible : HamiltonianCycleUndirectedFeasible square :=
  ⟨by decide, square_graph ▸ isHamiltonian_cycleGraph_iff.mpr (.inr (by decide))⟩

/-- The decision problem accepts the square. -/
example : chordalBipartiteHamiltonianCircuitDec (bitEncode square) = true := by
  simp [chordalBipartiteHamiltonianCircuitDec, bitDecode_bitEncode, square_wellFormed,
    square_feasible]

/-- The edge `{0, 1}` of the path is a bridge, so the path is not Hamiltonian. -/
private theorem path_not_isHamiltonian : ¬ (Graph path).IsHamiltonian := by
  have hadj : ∀ u v : Fin 3, (Graph path).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1))
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := d.adj
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hd
  revert hd h1
  generalize d.snd = w
  intro h1 hd
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hadj] at hd
  fin_cases w <;> simp_all

/-- It rejects the path, a well-formed chordal bipartite graph that is not Hamiltonian. -/
example : WellFormed path ∧ chordalBipartiteHamiltonianCircuitDec (bitEncode path) = false := by
  have hb : (Graph path).IsBipartite :=
    ⟨Coloring.mk (fun v => (⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) fun {u v} h hc => by
      have hc' := congrArg Fin.val hc
      simp only at hc'
      fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h <;>
        simp at hc'⟩
  have hw : WellFormed path :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, hb,
      no_long_induced_cycle _ (by decide)⟩
  have hf : ¬ HamiltonianCycleUndirectedFeasible path := fun h => path_not_isHamiltonian h.2
  exact ⟨hw, by simp [chordalBipartiteHamiltonianCircuitDec, bitDecode_bitEncode, hf]⟩

/-- Malformed but feasible: the hexagon is a bipartite Hamiltonian cycle, but it is itself an
induced cycle of length six, so the chordality clause rejects it. -/
example : HamiltonianCycleUndirectedFeasible hexagon ∧ (Graph hexagon).IsBipartite ∧
    ¬ WellFormed hexagon ∧
      chordalBipartiteHamiltonianCircuitDec (bitEncode hexagon) = false := by
  have hw : ¬ WellFormed hexagon := fun h => h.2.2 6 le_rfl (by rw [hexagon_graph])
  exact ⟨⟨by decide, hexagon_graph ▸ isHamiltonian_cycleGraph_iff.mpr (.inr (by decide))⟩,
    hexagon_graph ▸ cycle_isBipartite 4 (by decide), hw,
    by simp [chordalBipartiteHamiltonianCircuitDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the triangle is Hamiltonian but not bipartite, as its three vertices need three
colors. -/
example : ¬ (Graph triangle).IsBipartite := by
  rintro ⟨c⟩
  have a := c.valid (show (Graph triangle).Adj 0 1 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have b := c.valid (show (Graph triangle).Adj 1 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have d := c.valid (show (Graph triangle).Adj 0 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  revert a b d
  generalize c 0 = x
  generalize c 1 = y
  generalize c 2 = z
  revert x y z
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chordalBipartiteHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [chordalBipartiteHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
