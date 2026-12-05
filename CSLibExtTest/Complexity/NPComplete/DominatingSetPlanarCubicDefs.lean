/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetPlanarCubicDefs

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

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

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetPlanarCubicDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetPlanarCubicDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic
