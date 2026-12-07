/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitSteinerTreeBoundedDegreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitSteinerTreeBoundedDegree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- The single edge `{0, 1}` of weight `1` with both ends as terminals and the budget `B`. -/
private abbrev edge (B : ℕ) : SteinerTreeInstance := (2, [(0, 1, 1)], [0, 1], B)

/-- The edge `{0, 1}` and the isolated vertex `2`, with terminals `0` and `2` and budget `1`. -/
private abbrev split3 : SteinerTreeInstance := (3, [(0, 1, 1)], [0, 2], 1)

private theorem edge_adj : (SteinerTree.Graph (edge 1) (edge 1).2.1).Adj 0 1 := by
  simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : SteinerTreeInstance) :
    unitSteinerTreeBoundedDegreeDec k (bitEncode i) = true ↔
      WellFormed k i ∧ SteinerTreeFeasible i := by
  simp [unitSteinerTreeBoundedDegreeDec, bitDecode_bitEncode]

/-- With the degree bound `1` the single edge is accepted: its edge joins the terminals within
the budget `1`. -/
example : unitSteinerTreeBoundedDegreeDec 1 (bitEncode (edge 1)) = true := by
  classical
  have hw : WellFormed 1 (edge 1) := by
    refine ⟨by unfold SteinerTree.WellFormed; decide, by decide, fun v => ?_, by decide⟩
    have h := (SteinerTree.Graph (edge 1) (edge 1).2.1).degree_lt_card_verts v
    simp only [Fintype.card_fin] at h
    convert Nat.lt_succ_iff.1 h
  have hf : SteinerTreeFeasible (edge 1) := by
    refine ⟨[(0, 1, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
    intro a ha ha' b hb hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact edge_adj.reachable
    · exact edge_adj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  simp [unitSteinerTreeBoundedDegreeDec, bitDecode_bitEncode, hw, hf]

/-- With the degree bound `0` the single edge is malformed: its ends have degree `1`. -/
example : ¬ WellFormed 0 (edge 1) := by
  classical
  rintro ⟨-, -, h, -⟩
  have hpos : 0 < (SteinerTree.Graph (edge 1) (edge 1).2.1).degree 0 :=
    (SimpleGraph.degree_pos_iff_exists_adj _ _).2 ⟨1, edge_adj⟩
  have h0 := h 0
  have : (SteinerTree.Graph (edge 1) (edge 1).2.1).degree 0 = 0 := by
    convert Nat.le_zero.1 h0
  omega

/-- The terminal `2` is isolated, so no sublist of the edges joins it to `0`: with the degree
bound `2` the instance is a well-formed no-instance. -/
example : WellFormed 2 split3 ∧ unitSteinerTreeBoundedDegreeDec 2 (bitEncode split3) = false := by
  classical
  have hw : WellFormed 2 split3 := by
    refine ⟨by unfold SteinerTree.WellFormed; decide, by decide, fun v => ?_, by decide⟩
    have h := (SteinerTree.Graph split3 split3.2.1).degree_lt_card_verts v
    simp only [Fintype.card_fin] at h
    convert Nat.lt_succ_iff.1 h
  have hf : ¬ SteinerTreeFeasible split3 := by
    rintro ⟨T, hT, -, -, hreach⟩
    obtain ⟨p⟩ := (hreach 0 (by simp) (by decide) 2 (by simp) (by decide)).symm
    rcases List.sublist_singleton.1 hT with rfl | rfl <;>
      cases p with
      | cons h _ => simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  exact ⟨hw, by simp [unitSteinerTreeBoundedDegreeDec, bitDecode_bitEncode, hf]⟩

/-- Every edge must have weight `1`, and the budget must be positive. -/
example : ¬ WellFormed 1 ((2, [(0, 1, 2)], [0, 1], 2) : SteinerTreeInstance) ∧
    ¬ WellFormed 1 (edge 0) :=
  ⟨fun h => absurd (h.2.1 (0, 1, 2) (by simp)) (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : unitSteinerTreeBoundedDegreeDec k [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [unitSteinerTreeBoundedDegreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitSteinerTreeBoundedDegree
