/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DistributedSatisficingDefs

namespace MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : DistributedSatisficingInstance) :
    distributedSatisficingDec (bitEncode i) = true ↔
      WellFormed i ∧ DistributedSatisficingFeasible i := by
  simp [distributedSatisficingDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : DistributedSatisficingInstance)
    (h : ¬ WellFormed i) : distributedSatisficingDec (bitEncode i) = false := by
  simp [distributedSatisficingDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : distributedSatisficingDec [true] = false := by
  have h : bitDecode (α := DistributedSatisficingInstance) [true] = none := rfl
  simp [distributedSatisficingDec, h]

/-- One observation and one decision per agent, with the single quadruple allowed. -/
example : distributedSatisficingDec (bitEncode (1, 1, 1, 1, [(0, 0, 0, 0)])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 0, fun _ => 0, by decide⟩

/-- With no allowed quadruple and some observations, no pair of rules works. -/
example : ¬ DistributedSatisficingFeasible (1, 1, 1, 1, []) := by
  rintro ⟨gI, gII, h⟩
  simpa using h 0 0

/-- A quadruple naming a missing decision is malformed, so the instance is rejected. -/
example : distributedSatisficingDec (bitEncode (1, 1, 1, 1, [(0, 0, 1, 0)])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing
