/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesDefs

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AchromaticNumberInstance) :
    achromaticNumberTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ AchromaticNumberFeasible i := by
  simp [achromaticNumberTreesDec, bitDecode_bitEncode]

/-- The single edge `{0, 1}` is the path on two vertices. -/
private theorem edge_graph :
    Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = SimpleGraph.pathGraph 2 := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The single edge `{0, 1}` is a tree. -/
private theorem edge_isTree : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree := by
  rw [edge_graph]
  exact SimpleGraph.isTree_pathGraph.2 (by decide)

/-- The triangle on `0, 1, 2` is the complete graph on three vertices. -/
private theorem triangle_graph :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The decision problem accepts the single edge with the bound `2`. -/
example : achromaticNumberTreesDec
    (bitEncode ((2, [(0, 1)], 2) : AchromaticNumberInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : AchromaticNumberInstance) :=
    ⟨by unfold AchromaticNumber.WellFormed; decide, edge_isTree, by decide⟩
  have hf : AchromaticNumberFeasible (2, [(0, 1)], 2) := ⟨2, le_rfl, [0, 1], by decide⟩
  simp [achromaticNumberTreesDec, bitDecode_bitEncode, hw, hf]

/-- The single edge is a well-formed tree instance, but two vertices cannot use three colors:
the bound `3` is rejected. -/
example : achromaticNumberTreesDec
    (bitEncode ((2, [(0, 1)], 3) : AchromaticNumberInstance)) = false := by
  have hw : WellFormed ((2, [(0, 1)], 3) : AchromaticNumberInstance) :=
    ⟨by unfold AchromaticNumber.WellFormed; decide, edge_isTree, by decide⟩
  have hf : ¬ AchromaticNumberFeasible (2, [(0, 1)], 3) := by
    rintro ⟨q, hq, c, -, -, hused, -⟩
    dsimp only at hq hused
    obtain ⟨v0, h0, e0⟩ := hused 0 (by omega)
    obtain ⟨v1, h1, e1⟩ := hused 1 (by omega)
    obtain ⟨v2, h2, e2⟩ := hused 2 (by omega)
    rcases (by omega : v0 = 0 ∨ v0 = 1) with rfl | rfl <;>
      rcases (by omega : v1 = 0 ∨ v1 = 1) with rfl | rfl <;>
      rcases (by omega : v2 = 0 ∨ v2 = 1) with rfl | rfl <;> omega
  simp [achromaticNumberTreesDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices are feasible for the bound `1` (one color, no pair to meet), but
they are not connected: the tree clause rejects them. -/
example : AchromaticNumberFeasible (2, [], 1) ∧
    achromaticNumberTreesDec (bitEncode ((2, [], 1) : AchromaticNumberInstance)) = false := by
  have hbot : Cslib.Complexity.Karp.edgeGraph 2 [] = ⊥ := by
    ext u v
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  have hw : ¬ WellFormed ((2, [], 1) : AchromaticNumberInstance) := by
    rintro ⟨-, ht, -⟩
    have h := ht.1.preconnected (0 : Fin 2) 1
    rw [hbot, SimpleGraph.reachable_bot] at h
    exact absurd h (by decide)
  exact ⟨⟨1, le_rfl, [0, 0], by decide⟩,
    by simp [achromaticNumberTreesDec, bitDecode_bitEncode, hw]⟩

/-- The triangle is feasible for the bound `3` (three colors, every pair on an edge), but it has
three edges on three vertices, so it is not a tree: the tree clause rejects it. -/
example : AchromaticNumberFeasible (3, [(0, 1), (1, 2), (0, 2)], 3) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 3) : AchromaticNumberInstance) := by
  refine ⟨⟨3, le_rfl, [0, 1, 2], by decide⟩, ?_⟩
  rintro ⟨-, ht, -⟩
  rw [triangle_graph] at ht
  classical
  have h := ht.card_edgeFinset
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simp at h

/-- The bound `0` is feasible, but the instance must have `0 < K`. -/
example : AchromaticNumberFeasible (2, [(0, 1)], 0) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : AchromaticNumberInstance) :=
  ⟨⟨2, by decide, [0, 1], by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- An edge listed in both directions is malformed for the underlying instance. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : AchromaticNumberInstance) := fun h =>
  absurd h.1 (by unfold AchromaticNumber.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : achromaticNumberTreesDec [true] = false := by
  have h : bitDecode (α := AchromaticNumberInstance) [true] = none := rfl
  simp [achromaticNumberTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees
