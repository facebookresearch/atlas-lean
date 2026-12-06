/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite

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

/-- The triangle is not 2-colorable. -/
private theorem triangle_not_bipartite (K : ℕ) : ¬ (Graph (triangle K)).IsBipartite := by
  intro h
  have hc := SimpleGraph.Colorable.cliqueFree (m := 3) h (by decide)
  rw [triangle_graph] at hc
  exact hc Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- A single edge is bipartite and has treewidth `1`: accepted with the bound `1`. -/
example : treewidthBipartiteDec (bitEncode (edge 1)) = true := by
  have hw : BipartiteWellFormed (edge 1) :=
    ⟨by unfold WellFormed; decide, (Graph (edge 1)).colorable_of_fintype⟩
  have hf : TreewidthFeasible (edge 1) := (top_feasible_iff (edge_graph 1)).2 (by decide)
  simp [treewidthBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- With the bound `0` the single edge is a well-formed no-instance. -/
example : BipartiteWellFormed (edge 0) ∧ treewidthBipartiteDec (bitEncode (edge 0)) = false := by
  have hw : BipartiteWellFormed (edge 0) :=
    ⟨by unfold WellFormed; decide, (Graph (edge 0)).colorable_of_fintype⟩
  have hf : ¬ TreewidthFeasible (edge 0) := by rw [top_feasible_iff (edge_graph 0)]; decide
  exact ⟨hw, by simp [treewidthBipartiteDec, bitDecode_bitEncode, hf]⟩

/-- The triangle has treewidth `2` but is not bipartite: rejected with the bound `2`. -/
example : TreewidthFeasible (triangle 2) ∧
    treewidthBipartiteDec (bitEncode (triangle 2)) = false := by
  have hf : TreewidthFeasible (triangle 2) := (top_feasible_iff (triangle_graph 2)).2 (by decide)
  have hw : ¬ BipartiteWellFormed (triangle 2) := fun h => triangle_not_bipartite 2 h.2
  exact ⟨hf, by simp [treewidthBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthBipartiteDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite
