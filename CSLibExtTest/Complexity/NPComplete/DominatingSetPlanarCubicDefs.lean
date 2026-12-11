/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetPlanarCubicDefs
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.CompleteGraphFour (k4Graph_isPlanar)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetPlanarCubicDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetPlanarCubicDec, bitDecode_bitEncode]

/-- A single vertex dominates itself. -/
example : DominatingSet.DominatingSetFeasible ((1, [], 1) : DominatingSet.DominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
example : ¬ DominatingSet.DominatingSetFeasible ((2, [], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨S, hS, hdom⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- One vertex has degree `0`, not `3`, so it is malformed here although it dominates itself. -/
example : dominatingSetPlanarCubicDec (bitEncode ((1, [], 1) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 1) : DominatingSet.DominatingSetInstance) := by
    rintro ⟨-, h⟩
    open Classical in
    have hlt := SimpleGraph.degree_lt_card_verts (G := DominatingSet.Graph ((1, [], 1) : DominatingSet.DominatingSetInstance)) 0
    rw [h 0] at hlt
    simp at hlt
  simp [dominatingSetPlanarCubicDec, bitDecode_bitEncode, hw]

/-- The complete graph `K₄`, with bound `1`. -/
private abbrev k4 : DominatingSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1)

/-- Any two distinct vertices of `K₄` are adjacent. -/
private theorem k4_adj (u v : Fin 4) : (Graph k4).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

open Classical in
/-- Every vertex of `K₄` has the three other vertices as neighbours. -/
private theorem k4_regular : (Graph k4).IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (Graph k4).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, k4_adj, eq_comm]
  rw [this]
  simp

/-- `K₄` is planar and cubic, and any one vertex dominates it. -/
example : dominatingSetPlanarCubicDec (bitEncode k4) = true := by
  refine (dec_bitEncode _).2 ⟨⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide,
    k4Graph_isPlanar, fun v => (k4_regular v).le⟩, k4_regular⟩, {0}, by simp,
    fun v => ?_⟩
  by_cases hv : v = 0
  · exact Or.inl (by simp [hv])
  · exact Or.inr ⟨0, by simp, (k4_adj 0 v).2 (Ne.symm hv)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetPlanarCubicDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetPlanarCubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic
