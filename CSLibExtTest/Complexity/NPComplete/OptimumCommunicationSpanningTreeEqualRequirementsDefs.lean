/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimumCommunicationSpanningTreeEqualRequirementsDefs

namespace MetaMathlibExt.Complexity.NPComplete.OptimumCommunicationSpanningTreeEqualRequirements

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.OptimumCommunicationSpanningTree

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OptimumCommunicationSpanningTreeInstance) :
    optimumCommunicationSpanningTreeEqualRequirementsDec (bitEncode i) = true ↔ WellFormed i ∧ OptimumCommunicationSpanningTreeFeasible i := by
  simp [optimumCommunicationSpanningTreeEqualRequirementsDec, bitDecode_bitEncode]

/-- One vertex is a tree with no pairs to serve, of cost `0`. -/
example :
    optimumCommunicationSpanningTreeEqualRequirementsDec
        (bitEncode ((1, [[0]], [[0]], 0) : OptimumCommunicationSpanningTreeInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by
      unfold OptimumCommunicationSpanningTree.WellFormed SymmetricZeroDiagonal; decide,
    0, fun u v h => absurd (Subsingleton.elim u v) h⟩, ⊥, .of_subsingleton,
    fun u v => (Subsingleton.elim u v) ▸ .nil, fun u v => ?_, ?_⟩
  · obtain rfl := Subsingleton.elim u v
    exact .nil
  · simp

/-- Requirements `1` and `2` on two pairs are malformed here, though the matrix is symmetric
with zero diagonal. -/
example :
    OptimumCommunicationSpanningTree.WellFormed
        ((3, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 9) :
          OptimumCommunicationSpanningTreeInstance) ∧
      optimumCommunicationSpanningTreeEqualRequirementsDec (bitEncode
        ((3, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 9) :
          OptimumCommunicationSpanningTreeInstance)) = false := by
  have hw : ¬ WellFormed
      ((3, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 9) :
        OptimumCommunicationSpanningTreeInstance) := by
    rintro ⟨-, c, hc⟩
    have h1 := hc 0 1 (by decide)
    have h2 := hc 0 2 (by decide)
    simp [requirement] at h1 h2
    omega
  exact ⟨by unfold OptimumCommunicationSpanningTree.WellFormed SymmetricZeroDiagonal; decide,
    by simp [optimumCommunicationSpanningTreeEqualRequirementsDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : optimumCommunicationSpanningTreeEqualRequirementsDec [true] = false := by
  have h : bitDecode (α := OptimumCommunicationSpanningTreeInstance) [true] = none := rfl
  simp [optimumCommunicationSpanningTreeEqualRequirementsDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimumCommunicationSpanningTreeEqualRequirements
