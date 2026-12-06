/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthLocallyConnectedDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected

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

/-- In the triangle the neighbourhood of a vertex is the other two vertices, which are
adjacent. -/
private theorem triangle_locallyConnected (K : ℕ) (v : Fin 3) :
    ((Graph (triangle K)).induce ((Graph (triangle K)).neighborSet v)).Connected := by
  rw [triangle_graph, SimpleGraph.neighborSet_top]
  have : Nonempty (({v}ᶜ : Set (Fin 3))) := by
    fin_cases v
    exacts [⟨⟨1, by decide⟩⟩, ⟨⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩⟩]
  convert SimpleGraph.connected_top (V := (({v}ᶜ : Set (Fin 3))))
  ext ⟨a, _⟩ ⟨b, _⟩
  simp [Subtype.ext_iff]

/-- The triangle is locally connected and has treewidth `2`: accepted with the bound `2`. -/
example : treewidthLocallyConnectedDec (bitEncode (triangle 2)) = true := by
  have hw : LocallyConnectedWellFormed (triangle 2) :=
    ⟨by unfold WellFormed; decide, triangle_locallyConnected 2⟩
  have hf : TreewidthFeasible (triangle 2) := (top_feasible_iff (triangle_graph 2)).2 (by decide)
  simp [treewidthLocallyConnectedDec, bitDecode_bitEncode, hw, hf]

/-- The neighbourhood `{0, 2}` of the middle vertex of the path has no edge, so the path is not
locally connected. -/
example : ¬ LocallyConnectedWellFormed (path 1) := by
  rintro ⟨-, h⟩
  have hadj : ∀ u v : Fin 3, (Graph (path 1)).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have h0 : (0 : Fin 3) ∈ (Graph (path 1)).neighborSet 1 := (hadj 1 0).2 (by decide)
  have h2 : (2 : Fin 3) ∈ (Graph (path 1)).neighborSet 1 := (hadj 1 2).2 (by decide)
  obtain ⟨q⟩ := (h 1).preconnected ⟨0, h0⟩ ⟨2, h2⟩
  obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hd⟩, -, ha0, hb0⟩ :=
    q.exists_boundary_dart {x | (x : Fin 3) = 0} rfl (by simp)
  simp only [Set.mem_ofPred_eq] at ha0 hb0
  subst ha0
  simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, hadj] at hd
  simp only [SimpleGraph.mem_neighborSet, hadj] at hb
  fin_cases b <;> simp_all

/-- A vertex with no neighbours has an empty neighbourhood, which induces no connected graph:
a graph with an isolated vertex is never locally connected. -/
example : ¬ LocallyConnectedWellFormed ((1, [], 0) : TreewidthInstance) := by
  rintro ⟨-, h⟩
  obtain ⟨⟨x, hx⟩⟩ := (h 0).nonempty
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hx

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthLocallyConnectedDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthLocallyConnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected
