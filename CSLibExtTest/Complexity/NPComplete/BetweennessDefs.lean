/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BetweennessDefs

namespace MetaMathlibExt.Complexity.NPComplete.Betweenness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : BetweennessInstance) :
    betweennessDec (bitEncode i) = true ↔
      WellFormed i ∧ BetweennessFeasible i := by
  simp [betweennessDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : BetweennessInstance)
    (h : ¬ WellFormed i) : betweennessDec (bitEncode i) = false := by
  simp [betweennessDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : betweennessDec [true] = false := by
  have h : bitDecode (α := BetweennessInstance) [true] = none := rfl
  simp [betweennessDec, h]

/-- `1` between `0` and `2` holds in the order `0, 1, 2`. -/
example : betweennessDec (bitEncode (3, [(0, 1, 2)])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [0, 1, 2], by decide, by decide⟩

/-- The order may run either way: `1` between `0` and `2` also holds in `2, 1, 0`. -/
example : BetweennessFeasible (3, [(0, 1, 2)]) := ⟨[2, 1, 0], by decide, by decide⟩

/-- A triple with a repeated element is malformed, so the instance is rejected. -/
example : betweennessDec (bitEncode (3, [(0, 0, 2)])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.Betweenness
