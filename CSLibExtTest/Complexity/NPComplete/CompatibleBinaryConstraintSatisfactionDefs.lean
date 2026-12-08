/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CompatibleBinaryConstraintSatisfactionDefs

namespace MetaMathlibExt.Complexity.NPComplete.CompatibleBinaryConstraintSatisfaction

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : CompatibleBinaryConstraintSatisfactionInstance) :
    compatibleBinaryConstraintSatisfactionDec (bitEncode i) = true ↔
      WellFormed i ∧ CompatibleBinaryConstraintSatisfactionFeasible i := by
  simp [compatibleBinaryConstraintSatisfactionDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : CompatibleBinaryConstraintSatisfactionInstance)
    (h : ¬ WellFormed i) : compatibleBinaryConstraintSatisfactionDec (bitEncode i) = false := by
  simp [compatibleBinaryConstraintSatisfactionDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : compatibleBinaryConstraintSatisfactionDec [true] = false := by
  have h : bitDecode (α := CompatibleBinaryConstraintSatisfactionInstance) [true] = none := rfl
  simp [compatibleBinaryConstraintSatisfactionDec, h]

/-- Two variables with domain `{0}` and the constraint allowing `(0, 0)`: both variables can be
kept, so `K = 2` is met. -/
example : compatibleBinaryConstraintSatisfactionDec
    (bitEncode (([[0], [0]], [(0, 1, [(0, 0)])]), 2)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide,
    {0, 1}, fun _ => 0, by decide, by decide, by decide, by decide⟩

/-- With an empty allowed set the two variables cannot both be kept, but one can. -/
example : CompatibleBinaryConstraintSatisfactionFeasible (([[0], [0]], [(0, 1, [])]), 1) :=
  ⟨{0}, fun _ => 0, by decide, by decide, by decide, by decide⟩

/-- A bound `K = 0` is malformed, so the instance is rejected. -/
example : compatibleBinaryConstraintSatisfactionDec
    (bitEncode (([[0], [0]], [(0, 1, [(0, 0)])]), 0)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.CompatibleBinaryConstraintSatisfaction
