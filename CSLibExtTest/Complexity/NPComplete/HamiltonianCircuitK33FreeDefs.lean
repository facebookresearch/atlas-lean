/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitK33FreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitK33Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free (HasK33Subdivision)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitK33FreeDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitK33FreeDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianCycleUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A `K₃,₃` subdivision needs six distinct branch vertices. -/
private theorem not_hasK33Subdivision_of_card {n : ℕ} (hn : n < 6) (G : SimpleGraph (Fin n)) :
    ¬ HasK33Subdivision G := by
  rintro ⟨a, b, -, hinj, -, -⟩
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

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

/-- The triangle has three vertices, too few for a `K₃,₃` subdivision, and a Hamiltonian cycle: the
decision problem accepts. -/
example : hamiltonianCircuitK33FreeDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      not_hasK33Subdivision_of_card (by decide) _⟩
  simp [hamiltonianCircuitK33FreeDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- The path is `K₃,₃`-free but has no Hamiltonian cycle: the decision problem rejects. -/
example : WellFormed path ∧ hamiltonianCircuitK33FreeDec (bitEncode path) = false :=
  ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      not_hasK33Subdivision_of_card (by decide) _⟩,
    by simp [hamiltonianCircuitK33FreeDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The complete bipartite graph between `0, 1, 2` and `3, 4, 5`. -/
private abbrev k33 : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)])

/-- The cycle `0, 3, 1, 4, 2, 5, 0` passes through every vertex of `K₃,₃`. -/
private theorem k33_isHamiltonian : (Graph k33).IsHamiltonian := by
  have a : ∀ u v : Fin 6, (u, v) ∈ [(0, 3), (3, 1), (1, 4), (4, 2), (2, 5), (5, 0)] →
      (Graph k33).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  refine fun _ => ⟨0,
      (.cons (a 0 3 (by simp)) (.cons (a 3 1 (by simp)) (.cons (a 1 4 (by simp))
          (.cons (a 4 2 (by simp)) (.cons (a 2 5 (by simp)) (.cons (a 5 0 (by simp)) .nil)))))),
              ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

/-- `K₃,₃` contains itself: its nine edges are the nine branch paths. -/
private theorem k33_hasK33Subdivision : HasK33Subdivision (Graph k33) := by
  have hadj : ∀ i j : Fin 3, (Graph k33).Adj (![0, 1, 2] i) (![3, 4, 5] j) := by
    intro i j
    rw [graph_adj]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨![0, 1, 2], ![3, 4, 5], fun i j => (hadj i j).toWalk, by decide, fun i j => ?_,
    fun i j k l _ v hv _ => ?_⟩
  · simp [SimpleGraph.Walk.isPath_def, (hadj i j).ne]
  · simpa using hv

/-- `K₃,₃` is a well-formed HAMILTONIAN CIRCUIT instance with a Hamiltonian cycle, but it contains
a `K₃,₃` subdivision: the decision problem rejects it. -/
example : HamiltonianCycleUndirected.WellFormed k33 ∧ HamiltonianCycleUndirectedFeasible k33 ∧
    hamiltonianCircuitK33FreeDec (bitEncode k33) = false := by
  have hw : ¬ WellFormed k33 := fun h => h.2 k33_hasK33Subdivision
  exact ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ⟨by decide, k33_isHamiltonian⟩,
    by simp [hamiltonianCircuitK33FreeDec, bitDecode_bitEncode, hw]⟩

/-- A self-loop is malformed for the underlying HAMILTONIAN CIRCUIT instance. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 1)]) : HamiltonianCycleUndirectedInstance) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCircuitK33FreeDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitK33FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitK33Free
