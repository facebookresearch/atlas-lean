/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthHamiltonianDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-- A single edge `{0, 1}` with the bound `K`. -/
private abbrev edge (K : ℕ) : TreewidthInstance := (2, [(0, 1)], K)

/-- The triangle on `0, 1, 2` with the bound `K`. -/
private abbrev triangle (K : ℕ) : TreewidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

private theorem edge_graph (K : ℕ) : Graph (edge K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A complete graph on `n` vertices has treewidth at most `K` exactly when `n ≤ K + 1`. -/
private theorem top_feasible_iff {i : TreewidthInstance} (h : Graph i = ⊤) :
    TreewidthFeasible i ↔ i.1 ≤ i.2.2 + 1 := by
  rw [treewidthFeasible_iff, h, SimpleGraph.hasTreewidthAtMost_top_iff, Fintype.card_fin]

/-- The path `0 - 1 - 2` with the bound `K`. -/
private abbrev path (K : ℕ) : TreewidthInstance := (3, [(0, 1), (1, 2)], K)

private theorem top_isHamiltonian : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The triangle has a Hamiltonian cycle and treewidth `2`: accepted with the bound `2`. -/
example : treewidthHamiltonianDec (bitEncode (triangle 2)) = true := by
  have hw : HamiltonianWellFormed (triangle 2) := by
    refine ⟨by unfold WellFormed; decide, ?_⟩
    rw [triangle_graph]
    exact ⟨0, top_isHamiltonian.exists_isHamiltonianCycle 0⟩
  have hf : TreewidthFeasible (triangle 2) := (top_feasible_iff (triangle_graph 2)).2 (by decide)
  simp [treewidthHamiltonianDec, bitDecode_bitEncode, hw, hf]

/-- The edge `{0, 1}` of the path is a bridge, so the path has no Hamiltonian cycle. -/
example : ¬ HamiltonianWellFormed (path 1) := by
  rintro ⟨-, a, p, hp⟩
  have hadj : ∀ u v : Fin 3, (Graph (path 1)).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  refine SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1)) ?_ hp.isHamiltonian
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

/-- With the bound `1` the triangle is a well-formed no-instance. -/
example : treewidthHamiltonianDec (bitEncode (triangle 1)) = false := by
  have hf : ¬ TreewidthFeasible (triangle 1) := by rw [top_feasible_iff (triangle_graph 1)]; decide
  simp [treewidthHamiltonianDec, bitDecode_bitEncode, hf]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthHamiltonianDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian
