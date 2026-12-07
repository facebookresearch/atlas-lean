/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverDefs

namespace MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BicliqueEdgeCoverInstance) :
    bicliqueEdgeCoverDec (bitEncode i) = true ↔ WellFormed i ∧ BicliqueEdgeCoverFeasible i := by
  simp [bicliqueEdgeCoverDec, bitDecode_bitEncode]

/-- One biclique `({0}, {0})` covers the single edge. -/
example :
    bicliqueEdgeCoverDec (bitEncode ((1, 1, [(0, 0)], 1) : BicliqueEdgeCoverInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [([0], [0])], by simp, by simp, by simp⟩

/-- An edge needs a biclique, so the bound `0` fails. -/
example :
    WellFormed ((1, 1, [(0, 0)], 0) : BicliqueEdgeCoverInstance) ∧
      bicliqueEdgeCoverDec (bitEncode ((1, 1, [(0, 0)], 0) : BicliqueEdgeCoverInstance)) =
        false := by
  have hf : ¬ BicliqueEdgeCoverFeasible ((1, 1, [(0, 0)], 0) : BicliqueEdgeCoverInstance) := by
    rintro ⟨bs, hlen, -, h⟩
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    simpa using h (0, 0) (by simp)
  exact ⟨by unfold WellFormed; decide, by simp [bicliqueEdgeCoverDec, bitDecode_bitEncode, hf]⟩

/-- An edge whose right endpoint is outside the right side is malformed. -/
example :
    bicliqueEdgeCoverDec (bitEncode ((1, 1, [(0, 1)], 1) : BicliqueEdgeCoverInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, 1, [(0, 1)], 1) : BicliqueEdgeCoverInstance) := by
    unfold WellFormed; decide
  simp [bicliqueEdgeCoverDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : bicliqueEdgeCoverDec [true] = false := by
  have h : bitDecode (α := BicliqueEdgeCoverInstance) [true] = none := rfl
  simp [bicliqueEdgeCoverDec, h]

end MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover
