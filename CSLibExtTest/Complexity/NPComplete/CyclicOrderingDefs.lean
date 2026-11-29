/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CyclicOrderingDefs

namespace MetaMathlibExt.Complexity.NPComplete.CyclicOrdering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : CyclicOrderingInstance) :
    cyclicOrderingDec (bitEncode i) = true ↔
      WellFormed i ∧ CyclicOrderingFeasible i := by
  simp [cyclicOrderingDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : CyclicOrderingInstance)
    (h : ¬ WellFormed i) : cyclicOrderingDec (bitEncode i) = false := by
  simp [cyclicOrderingDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : cyclicOrderingDec [true] = false := by
  have h : bitDecode (α := CyclicOrderingInstance) [true] = none := rfl
  simp [cyclicOrderingDec, h]

/-- The identity puts `(0, 1, 2)` in cyclic order. -/
example : cyclicOrderingDec (bitEncode (3, [(0, 1, 2)])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, id, Function.injective_id, by decide⟩

/-- Cyclic order allows rotations: `(1, 2, 0)` is also in order under the identity. -/
example : CyclicOrderingFeasible (3, [(1, 2, 0)]) := ⟨id, Function.injective_id, by decide⟩

/-- A triple with a repeated element is malformed, so the instance is rejected. -/
example : cyclicOrderingDec (bitEncode (3, [(0, 0, 2)])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.CyclicOrdering
