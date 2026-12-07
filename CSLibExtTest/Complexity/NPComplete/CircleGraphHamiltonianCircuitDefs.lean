/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CircleGraphHamiltonianCircuitInstance) :
    circleGraphHamiltonianCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ CircleGraphHamiltonianCircuitFeasible i := by
  simp [circleGraphHamiltonianCircuitDec, bitDecode_bitEncode]

/-- Three pairwise interleaving chords. -/
private abbrev triangle : CircleGraphHamiltonianCircuitInstance := [(0, 3), (1, 4), (2, 5)]

/-- Three chords in a row: the first two and the last two interleave, the outer two do not. -/
private abbrev path : CircleGraphHamiltonianCircuitInstance := [(0, 2), (1, 4), (3, 5)]

private theorem triangle_graph : circleGraph triangle = ⊤ := by
  ext u v
  simp only [circleGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The cycle `0, 1, 2, 0` visits every vertex of the triangle once. -/
private theorem top_isHamiltonian : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The edge between the first two chords is a bridge, so the path is not Hamiltonian. -/
private theorem path_not_isHamiltonian : ¬ (circleGraph path).IsHamiltonian := by
  have hadj : ∀ u v : Fin 3, (circleGraph path).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => by
      simp only [circleGraph, SimpleGraph.fromRel_adj]
      fin_cases u <;> fin_cases v <;> decide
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

/-- Three pairwise interleaving chords form a triangle, which is Hamiltonian: accepted. -/
example : circleGraphHamiltonianCircuitDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by unfold WellFormed; decide
  have hf : CircleGraphHamiltonianCircuitFeasible triangle :=
    ⟨le_rfl, triangle_graph ▸ top_isHamiltonian⟩
  simp [circleGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw, hf]

/-- Three chords in a row form a path, a well-formed instance with no Hamiltonian circuit:
rejected. -/
example : circleGraphHamiltonianCircuitDec (bitEncode path) = false := by
  have hw : WellFormed path := by unfold WellFormed; decide
  have hf : ¬ CircleGraphHamiltonianCircuitFeasible path := fun h => path_not_isHamiltonian h.2
  simp [circleGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw, hf]

/-- Mathlib counts the one-vertex graph as Hamiltonian; the bound of three vertices rejects a
single chord. -/
example : (circleGraph [(0, 1)]).IsHamiltonian ∧
    circleGraphHamiltonianCircuitDec (bitEncode ([(0, 1)] : CircleGraphHamiltonianCircuitInstance))
      = false := by
  have hf : ¬ CircleGraphHamiltonianCircuitFeasible [(0, 1)] := fun h => absurd h.1 (by decide)
  exact ⟨fun h => (h (by simp)).elim, by simp [circleGraphHamiltonianCircuitDec,
    bitDecode_bitEncode, hf]⟩

/-- A chord written with its endpoints in decreasing order is malformed. -/
example : ¬ WellFormed [(3, 0), (1, 4), (2, 5)] := by unfold WellFormed; decide

/-- Two chords sharing the endpoint `3` are malformed. -/
example : ¬ WellFormed [(0, 3), (1, 3), (2, 5)] := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : circleGraphHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := CircleGraphHamiltonianCircuitInstance) [true] = none := rfl
  simp [circleGraphHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit
