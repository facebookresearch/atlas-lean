/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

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

/-- Three vertices and no edges, with the bound `K`. -/
private abbrev empty3 (K : ℕ) : TreewidthInstance := (3, [], K)

private theorem empty3_compl (K : ℕ) : (Graph (empty3 K))ᶜ = ⊤ := by
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle is co-bipartite (its complement has no edges) and has treewidth `2`. -/
example : treewidthCoBipartiteDec (bitEncode (triangle 2)) = true := by
  have hw : CoBipartiteWellFormed (triangle 2) := by
    refine ⟨by unfold WellFormed; decide, ?_⟩
    rw [triangle_graph, compl_top]
    exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => by simp at h⟩
  have hf : TreewidthFeasible (triangle 2) := (top_feasible_iff (triangle_graph 2)).2 (by decide)
  simp [treewidthCoBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- With the bound `1` the triangle is a well-formed no-instance. -/
example : treewidthCoBipartiteDec (bitEncode (triangle 1)) = false := by
  have hf : ¬ TreewidthFeasible (triangle 1) := by rw [top_feasible_iff (triangle_graph 1)]; decide
  simp [treewidthCoBipartiteDec, bitDecode_bitEncode, hf]

/-- Three isolated vertices are not co-bipartite: their complement is a triangle. -/
example : ¬ CoBipartiteWellFormed (empty3 0) := by
  rintro ⟨-, h⟩
  rw [empty3_compl] at h
  have hc := SimpleGraph.Colorable.cliqueFree (m := 3) h (by decide)
  exact hc Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthCoBipartiteDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthCoBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
