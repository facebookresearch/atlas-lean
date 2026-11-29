/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneralizedSatisfiabilityFixedDefs

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityFixed

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The fixed sequence: the single unary relation `{T}`. -/
private abbrev S : List Relation := [(1, [[true]])]

private theorem accepts_encoding (j : GeneralizedSatisfiabilityFixedInstance) :
    generalizedSatisfiabilityFixedDec S (bitEncode j) = true ↔
      WellFormed S j ∧
        GeneralizedSatisfiability.GeneralizedSatisfiabilityFeasible (toInstance S j) := by
  simp [generalizedSatisfiabilityFixedDec, bitDecode_bitEncode]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : generalizedSatisfiabilityFixedDec S [true] = false := by
  have h : bitDecode (α := GeneralizedSatisfiabilityFixedInstance) [true] = none := rfl
  simp [generalizedSatisfiabilityFixedDec, h]

/-- `{T}` contains the all-true tuple, which is Schaefer's first alternative. -/
example : SchaeferCondition S := Or.inl (by decide)

/-- `Holds` reads the coordinates `0, …, k - 1` of the assignment. -/
example : Holds (1, [[true]]) (fun _ => true) := by unfold Holds; decide

/-- Pairing each collection with its relation: `{T}(x₀)` is satisfied by `x₀ = T`. -/
example : generalizedSatisfiabilityFixedDec S (bitEncode (1, [[[0]]])) = true :=
  (accepts_encoding _).2 ⟨by
    unfold WellFormed GeneralizedSatisfiability.WellFormed toInstance; decide,
    fun _ => true, by unfold toInstance; decide⟩

/-- One collection per relation is required: an instance with none is malformed and
rejected. -/
example : generalizedSatisfiabilityFixedDec S
    (bitEncode ((1, []) : GeneralizedSatisfiabilityFixedInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact absurd ((accepts_encoding _).1 h).1.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityFixed
