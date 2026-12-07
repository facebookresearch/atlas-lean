/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismDefs

namespace MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PartitionedGraphIsomorphismInstance) :
    partitionedGraphIsomorphismDec (bitEncode i) = true ↔ WellFormed i ∧ PartitionedGraphIsomorphismFeasible i := by
  simp [partitionedGraphIsomorphismDec, bitDecode_bitEncode]

/-- Each graph of the instance is a single edge on two vertices, in one part. -/
example :
    partitionedGraphIsomorphismDec
        (bitEncode ((2, [(0, 1)], 2, [(0, 1)], 1) : PartitionedGraphIsomorphismInstance)) =
          true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ => GraphG _, fun _ => GraphH _,
    fun k l h => absurd (Subsingleton.elim k l) h, iSup_const,
    fun k l h => absurd (Subsingleton.elim k l) h, iSup_const,
    fun _ => ⟨SimpleGraph.Iso.refl⟩⟩

/-- With one part, `G` (an edge) and `H` (no edge) must be isomorphic, and they are not. -/
example :
    WellFormed ((2, [(0, 1)], 2, [], 1) : PartitionedGraphIsomorphismInstance) ∧
      partitionedGraphIsomorphismDec
        (bitEncode ((2, [(0, 1)], 2, [], 1) : PartitionedGraphIsomorphismInstance)) = false := by
  have hf : ¬ PartitionedGraphIsomorphismFeasible
      ((2, [(0, 1)], 2, [], 1) : PartitionedGraphIsomorphismInstance) := by
    rintro ⟨Gs, Hs, -, hG, -, hH, hiso⟩
    have hG0 : Gs 0 = GraphG ((2, [(0, 1)], 2, [], 1) : PartitionedGraphIsomorphismInstance) := by
      rw [← hG, iSup_unique]
      rfl
    have hH0 : Hs 0 = GraphH ((2, [(0, 1)], 2, [], 1) : PartitionedGraphIsomorphismInstance) := by
      rw [← hH, iSup_unique]
      rfl
    obtain ⟨f⟩ := hiso 0
    have h01 : (Gs 0).Adj 0 1 := by
      rw [hG0]
      simp [GraphG, Cslib.Complexity.Karp.edgeGraph]
    have hno : ∀ a b, ¬ (Hs 0).Adj a b := by
      intro a b
      rw [hH0]
      simp [GraphH, Cslib.Complexity.Karp.edgeGraph]
    exact hno _ _ (f.map_adj_iff.2 h01)
  exact ⟨by unfold WellFormed; decide,
    by simp [partitionedGraphIsomorphismDec, bitDecode_bitEncode, hf]⟩

/-- Zero parts are malformed, although two edgeless graphs split into zero parts. -/
example :
    PartitionedGraphIsomorphismFeasible
        ((2, [], 2, [], 0) : PartitionedGraphIsomorphismInstance) ∧
      partitionedGraphIsomorphismDec
        (bitEncode ((2, [], 2, [], 0) : PartitionedGraphIsomorphismInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], 2, [], 0) : PartitionedGraphIsomorphismInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, ?_, fun k => k.elim0, ?_,
    fun k => k.elim0⟩, by simp [partitionedGraphIsomorphismDec, bitDecode_bitEncode, hw]⟩
  · rw [iSup_of_empty]
    ext u v
    simp [GraphG, Cslib.Complexity.Karp.edgeGraph]
  · rw [iSup_of_empty]
    ext u v
    simp [GraphH, Cslib.Complexity.Karp.edgeGraph]

/-- A self-loop in `H` is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, [(1, 1)], 1) : PartitionedGraphIsomorphismInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : partitionedGraphIsomorphismDec [true] = false := by
  have h : bitDecode (α := PartitionedGraphIsomorphismInstance) [true] = none := rfl
  simp [partitionedGraphIsomorphismDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism
