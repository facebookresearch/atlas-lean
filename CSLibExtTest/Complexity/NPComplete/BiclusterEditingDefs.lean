/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BiclusterEditingDefs

namespace MetaMathlibExt.Complexity.NPComplete.BiclusterEditing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BiclusterEditingInstance) :
    biclusterEditingDec (bitEncode i) = true ↔ WellFormed i ∧ BiclusterEditingFeasible i := by
  simp [biclusterEditingDec, bitDecode_bitEncode]

/-- A single edge is a bicluster graph, with no edit. -/
example :
    biclusterEditingDec (bitEncode ((1, 1, [(0, 0)], 0) : BiclusterEditingInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, ∅, by simp, fun u v _ => ?_⟩
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
  decide

/-- `edges` lists the pairs of the edge list. -/
example : edges ((2, 2, [(0, 1)], 0) : BiclusterEditingInstance) = {(0, 1)} := by decide

/-- A repeated edge is malformed, although a single edge needs no edit. -/
example :
    biclusterEditingDec
        (bitEncode ((1, 1, [(0, 0), (0, 0)], 0) : BiclusterEditingInstance)) = false := by
  have hw : ¬ WellFormed ((1, 1, [(0, 0), (0, 0)], 0) : BiclusterEditingInstance) := by
    unfold WellFormed; decide
  simp [biclusterEditingDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : biclusterEditingDec [true] = false := by
  have h : bitDecode (α := BiclusterEditingInstance) [true] = none := rfl
  simp [biclusterEditingDec, h]

end MetaMathlibExt.Complexity.NPComplete.BiclusterEditing
