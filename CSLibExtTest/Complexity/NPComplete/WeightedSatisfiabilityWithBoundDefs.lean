/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedSatisfiabilityWithBoundDefs

namespace MetaMathlibExt.Complexity.NPComplete.WeightedSatisfiabilityWithBound

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : WeightedSatisfiabilityWithBoundInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : WeightedSatisfiabilityWithBoundInstance) :
    weightedSatisfiabilityWithBoundDec (bitEncode i) = true ↔
      WellFormed i ∧ WeightedSatisfiabilityWithBoundFeasible i := by
  simp [weightedSatisfiabilityWithBoundDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : WeightedSatisfiabilityWithBoundInstance)
    (h : ¬ WellFormed i) : weightedSatisfiabilityWithBoundDec (bitEncode i) = false := by
  simp [weightedSatisfiabilityWithBoundDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : weightedSatisfiabilityWithBoundDec [true] = false := by
  have h : bitDecode (α := WeightedSatisfiabilityWithBoundInstance) [true] = none := rfl
  simp [weightedSatisfiabilityWithBoundDec, h]

/-- The expression `u₀` with weight `1`, `B = 1` and `K = 1`: making `u₀` true satisfies it
with measure `1`. -/
example : weightedSatisfiabilityWithBoundDec (enc (1, [(0, 0)], 1, [1], 1)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, _, rfl, fun _ => true, by decide⟩

/-- An unsatisfying assignment has measure `B`: with `u₀` false the measure is `B = 1`, which
already meets `K = 1`. -/
example : WeightedSatisfiabilityWithBoundFeasible (1, [(0, 0)], 1, [1], 1) :=
  ⟨_, rfl, fun _ => false, by decide⟩

/-- One weight per variable is required, so an empty weight list is rejected. -/
example : weightedSatisfiabilityWithBoundDec (enc (1, [(0, 0)], 1, [], 1)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.WeightedSatisfiabilityWithBound
