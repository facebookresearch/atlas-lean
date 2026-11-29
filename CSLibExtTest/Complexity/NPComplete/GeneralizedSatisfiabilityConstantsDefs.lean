/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneralizedSatisfiabilityConstantsDefs

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityConstants

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The fixed sequence: the single unary relation `{T}`. -/
private abbrev S : List GeneralizedSatisfiabilityFixed.Relation := [(1, [[true]])]

private theorem accepts_encoding (j : GeneralizedSatisfiabilityConstantsInstance) :
    generalizedSatisfiabilityConstantsDec S (bitEncode j) = true ↔
      WellFormed S j ∧ GeneralizedSatisfiabilityConstantsFeasible S j := by
  simp [generalizedSatisfiabilityConstantsDec, bitDecode_bitEncode]

private theorem rejects_malformed (j : GeneralizedSatisfiabilityConstantsInstance)
    (h : ¬ WellFormed S j) : generalizedSatisfiabilityConstantsDec S (bitEncode j) = false := by
  simp [generalizedSatisfiabilityConstantsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : generalizedSatisfiabilityConstantsDec S [true] = false := by
  have h : bitDecode (α := GeneralizedSatisfiabilityConstantsInstance) [true] = none := rfl
  simp [generalizedSatisfiabilityConstantsDec, h]

/-- Entries: `(0, x)` is the variable `x`, `(1, 1)` is `T` and `(1, 0)` is `F`. -/
example (t : ℕ → Bool) :
    entryValue t (0, 3) = t 3 ∧ entryValue t (1, 1) = true ∧ entryValue t (1, 0) = false := by
  simp [entryValue]

/-- The constant `T` in the relation `{T}` needs no variables. -/
example : generalizedSatisfiabilityConstantsDec S (bitEncode (0, [[[(1, 1)]]])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => true, by
    unfold entryValue; decide⟩

/-- The constant `F` is not in `{T}`, whatever the assignment. -/
example : ¬ GeneralizedSatisfiabilityConstantsFeasible S (0, [[[(1, 0)]]]) := by
  rintro ⟨t, h⟩
  simpa [entryValue] using h _ (List.mem_singleton_self _) [(1, 0)] (by simp)

/-- An entry `(1, 2)` is neither a variable nor a constant, so the instance is rejected. -/
example : generalizedSatisfiabilityConstantsDec S (bitEncode (0, [[[(1, 2)]]])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityConstants
