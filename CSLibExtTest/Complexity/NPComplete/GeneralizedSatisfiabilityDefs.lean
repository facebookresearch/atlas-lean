/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneralizedSatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : GeneralizedSatisfiabilityInstance) :
    generalizedSatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ GeneralizedSatisfiabilityFeasible i := by
  simp [generalizedSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : GeneralizedSatisfiabilityInstance)
    (h : ¬ WellFormed i) : generalizedSatisfiabilityDec (bitEncode i) = false := by
  simp [generalizedSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : generalizedSatisfiabilityDec [true] = false := by
  have h : bitDecode (α := GeneralizedSatisfiabilityInstance) [true] = none := rfl
  simp [generalizedSatisfiabilityDec, h]

/-- The unary relation `{T}` applied to `x₀` is satisfied by `x₀ = T`. -/
example : generalizedSatisfiabilityDec (bitEncode (1, [(1, [[true]], [[0]])])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => true, by decide⟩

/-- The empty relation applied to `x₀` cannot be satisfied. -/
example : ¬ GeneralizedSatisfiabilityFeasible (1, [(1, [], [[0]])]) := by
  rintro ⟨t, h⟩
  simpa using h _ (List.mem_singleton_self _) [0] (by simp)

/-- An arity `0` is malformed, so the instance is rejected. -/
example : generalizedSatisfiabilityDec
    (bitEncode ((1, [(0, [[]], [[]])]) : GeneralizedSatisfiabilityInstance)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiability
