/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthCubicDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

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

/-- The complete graph `K_4` with the bound `K`. -/
private abbrev k4 (K : ℕ) : TreewidthInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

private theorem k4_graph (K : ℕ) : Graph (k4 K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem k4_cubic (K : ℕ) : CubicWellFormed (k4 K) := by
  refine ⟨show WellFormed (k4 0) by unfold WellFormed; decide, ?_⟩
  rw [k4_graph]
  have h := SimpleGraph.IsRegularOfDegree.top (V := Fin 4)
  simp only [Fintype.card_fin] at h
  convert h

/-- `K_4` is cubic and has treewidth `3`: accepted with the bound `3`. -/
example : treewidthCubicDec (bitEncode (k4 3)) = true := by
  have hf : TreewidthFeasible (k4 3) := (top_feasible_iff (k4_graph 3)).2 (by decide)
  simp [treewidthCubicDec, bitDecode_bitEncode, k4_cubic, hf]

/-- With the bound `2` it is a well-formed no-instance. -/
example : CubicWellFormed (k4 2) ∧ treewidthCubicDec (bitEncode (k4 2)) = false := by
  have hf : ¬ TreewidthFeasible (k4 2) := by rw [top_feasible_iff (k4_graph 2)]; decide
  exact ⟨k4_cubic 2, by simp [treewidthCubicDec, bitDecode_bitEncode, hf]⟩

/-- The triangle is not cubic: a vertex of a graph on three vertices has at most two
neighbors. -/
example : TreewidthFeasible (triangle 2) ∧ ¬ CubicWellFormed (triangle 2) := by
  classical
  refine ⟨(top_feasible_iff (triangle_graph 2)).2 (by decide), ?_⟩
  rintro ⟨-, h⟩
  have h1 : (Graph (triangle 2)).degree 0 < 3 := by
    simpa using (Graph (triangle 2)).degree_lt_card_verts 0
  have : (3 : ℕ) < 3 := by
    convert h1 using 1
    convert (h.degree_eq 0).symm
  exact lt_irrefl _ this

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthCubicDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthCubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthCubic
