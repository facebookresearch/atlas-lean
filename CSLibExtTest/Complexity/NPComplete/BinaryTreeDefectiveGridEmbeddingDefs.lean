/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbeddingDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding

open MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
  (UnitLengthTreeGridEmbeddingInstance Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BinaryTreeDefectiveGridEmbeddingInstance) :
    binaryTreeDefectiveGridEmbeddingDec (bitEncode i) = true ↔
      WellFormed i ∧ BinaryTreeDefectiveGridEmbeddingFeasible i := by
  simp [binaryTreeDefectiveGridEmbeddingDec, bitDecode_bitEncode]

/-- The one-edge tree `0 — 1` on a grid with the fault flags `flags` and faulty segments
`segs`. -/
private abbrev edgeOn (flags : List (List Bool)) (segs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    BinaryTreeDefectiveGridEmbeddingInstance :=
  ((2, [(0, 1)]), flags, segs)

/-- The grid size is read from the flags: `h` rows and the length `w` of the first row. -/
example : rows (edgeOn [[false, false]] []) = 1 ∧ cols (edgeOn [[false, false]] []) = 2 ∧
    cols (edgeOn [] []) = 0 := ⟨rfl, rfl, rfl⟩

/-- The graph of the one-edge tree is the complete graph on two vertices. -/
private theorem edge_graph : Graph (2, [(0, 1)]) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The one-edge tree is a tree whose two vertices are leaves. -/
private theorem edge_tree : UnitLengthTreeGridEmbedding.WellFormed (2, [(0, 1)]) ∧
    ∀ v : Fin 2, ((Graph (2, [(0, 1)])).neighborSet v).ncard = 1 := by
  refine ⟨⟨by decide, ?_⟩, fun v => ?_⟩
  · rw [edge_graph]
    exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  · rw [edge_graph]
    fin_cases v
    · exact Set.ncard_eq_one.mpr ⟨1, by ext w; fin_cases w <;> simp⟩
    · exact Set.ncard_eq_one.mpr ⟨0, by ext w; fin_cases w <;> simp⟩

/-- The tree on a clean `1 × 2` grid is well formed. -/
private theorem clean_wellFormed : WellFormed (edgeOn [[false, false]] []) :=
  ⟨edge_tree.1, fun v => .inl (edge_tree.2 v), by decide, by decide, by decide, by decide,
    by decide⟩

/-- The left and right points of the `1 × 2` grid. -/
private def left : Fin 1 × Fin 2 := (0, 0)

/-- The right point of the `1 × 2` grid. -/
private def right : Fin 1 × Fin 2 := (0, 1)

/-- The two points of the `1 × 2` grid are neighbors. -/
private theorem left_adj_right :
    (SimpleGraph.pathGraph 1 □ SimpleGraph.pathGraph 2).Adj left right := by
  rw [SimpleGraph.boxProd_adj]
  simp [left, right, SimpleGraph.pathGraph_adj]

/-- The step between the two points of a clean grid is usable. -/
private theorem clean_step : UsableStep (edgeOn [[false, false]] []) left right :=
  ⟨left_adj_right, by unfold FaultyPoint left; decide, by unfold FaultyPoint right; decide,
    by unfold FaultySegment left right; decide⟩

/-- A faulty point or a faulty segment, listed in either order, blocks the step. -/
example : ¬ UsableStep (edgeOn [[false, true]] []) left right ∧
    ¬ UsableStep (edgeOn [[false, false]] [((0, 1), (0, 0))]) left right ∧
    ¬ UsableStep (edgeOn [[false, false]] [((0, 0), (0, 1))]) left right :=
  ⟨fun h => h.2.2.1 (by unfold FaultyPoint right; decide),
    fun h => h.2.2.2 (by unfold FaultySegment left right; decide),
    fun h => h.2.2.2 (by unfold FaultySegment left right; decide)⟩

/-- The tree maps onto the two points, its edge onto the step between them. -/
private theorem clean_feasible :
    BinaryTreeDefectiveGridEmbeddingFeasible (edgeOn [[false, false]] []) := by
  refine ⟨fun v => if v.1 = 0 then left else right, fun _ => [left, right], by decide,
    fun j u v huv => ?_, by decide, by decide, by decide⟩
  fin_cases j
  simp only [List.get, Prod.mk.injEq] at huv
  obtain ⟨hu, hv⟩ := huv
  have hu' : u = 0 := Fin.ext hu
  have hv' : v = 1 := Fin.ext hv
  subst hu' hv'
  exact List.isChainFromTo_pair_iff.mpr ⟨clean_step, rfl, rfl⟩

/-- On a grid whose points are all faulty no step is usable, so the edge has no path. -/
private theorem faulty_infeasible :
    ¬ BinaryTreeDefectiveGridEmbeddingFeasible (edgeOn [[true, true]] []) := by
  rintro ⟨φ, π, hinj, hpath, -⟩
  have hc := hpath 0 0 1 rfl
  have hne : φ 0 ≠ φ 1 := fun h => absurd (hinj h) (by decide)
  rcases hc.reflTransGen.cases_head with h | ⟨c, hstep, -⟩
  · exact hne h
  · exact hstep.2.1 (by
      obtain ⟨r, c⟩ := φ 0
      fin_cases r; fin_cases c <;> rfl)

/-- The decision problem accepts the tree on the clean grid. -/
example :
    binaryTreeDefectiveGridEmbeddingDec (bitEncode (edgeOn [[false, false]] [])) = true := by
  simp [binaryTreeDefectiveGridEmbeddingDec, bitDecode_bitEncode, clean_wellFormed,
    clean_feasible]

/-- It rejects the well-formed instance on the fully faulty grid. -/
example : WellFormed (edgeOn [[true, true]] []) ∧
    binaryTreeDefectiveGridEmbeddingDec (bitEncode (edgeOn [[true, true]] [])) = false :=
  ⟨⟨edge_tree.1, fun v => .inl (edge_tree.2 v), by decide, by decide, by decide, by decide,
    by decide⟩, by
    simp [binaryTreeDefectiveGridEmbeddingDec, bitDecode_bitEncode, faulty_infeasible]⟩

/-- Malformed but feasible: a second row shorter than the first; its missing flag reads as
not faulty, the embedding along the first row still works, and the decision problem rejects the
instance only through `WellFormed`. -/
example : BinaryTreeDefectiveGridEmbeddingFeasible (edgeOn [[false, false], [false]] []) ∧
    binaryTreeDefectiveGridEmbeddingDec (bitEncode (edgeOn [[false, false], [false]] [])) =
      false := by
  have hw : ¬ WellFormed (edgeOn [[false, false], [false]] []) :=
    fun h => absurd (h.2.2.2.2.1 [false] (by decide)) (by decide)
  let a : Fin 2 × Fin 2 := (0, 0)
  let b : Fin 2 × Fin 2 := (0, 1)
  have hadj : (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2).Adj a b := by
    rw [SimpleGraph.boxProd_adj]
    simp [a, b, SimpleGraph.pathGraph_adj]
  have hstep : UsableStep (edgeOn [[false, false], [false]] []) a b :=
    ⟨hadj, by unfold FaultyPoint; decide, by unfold FaultyPoint; decide,
      by unfold FaultySegment; decide⟩
  refine ⟨⟨fun v => if v.1 = 0 then a else b, fun _ => [a, b], by decide,
    fun j u v huv => ?_, by decide, by decide, by decide⟩, ?_⟩
  · fin_cases j
    simp only [List.get, Prod.mk.injEq] at huv
    obtain ⟨hu, hv⟩ := huv
    have hu' : u = 0 := Fin.ext hu
    have hv' : v = 1 := Fin.ext hv
    subst hu' hv'
    exact List.isChainFromTo_pair_iff.mpr ⟨hstep, rfl, rfl⟩
  · simp [binaryTreeDefectiveGridEmbeddingDec, bitDecode_bitEncode, hw]

/-- Malformed: a faulty segment that does not join a point to its right or lower neighbor, a
segment listed twice, or an empty grid. -/
example : ¬ WellFormed (edgeOn [[false, false]] [((0, 0), (0, 0))]) ∧
    ¬ WellFormed (edgeOn [[false, false]] [((0, 0), (0, 1)), ((0, 0), (0, 1))]) ∧
    ¬ WellFormed (edgeOn [] []) :=
  ⟨fun h => absurd (h.2.2.2.2.2.2 ((0, 0), (0, 0)) (by decide)).2.2 (by decide),
    fun h => absurd h.2.2.2.2.2.1 (by decide), fun h => absurd h.2.2.1 (by decide)⟩

/-- Malformed: the middle vertex of the path `0 — 1 — 2` has two neighbors, neither `1` nor
`3`. -/
example : ¬ WellFormed (((3, [(0, 1), (1, 2)]), [[false, false, false]], []) :
    BinaryTreeDefectiveGridEmbeddingInstance) := by
  intro h
  have hns : (Graph (3, [(0, 1), (1, 2)])).neighborSet 1 = {0, 2} := by
    ext w
    fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rcases h.2.1 1 with h1 | h1 <;> rw [hns, Set.ncard_pair (by decide)] at h1 <;> omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : binaryTreeDefectiveGridEmbeddingDec [true] = false := by
  have h : bitDecode (α := BinaryTreeDefectiveGridEmbeddingInstance) [true] = none := rfl
  simp [binaryTreeDefectiveGridEmbeddingDec, h]

end MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding
