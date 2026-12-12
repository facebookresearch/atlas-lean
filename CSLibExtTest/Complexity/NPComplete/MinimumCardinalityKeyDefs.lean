/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCardinalityKeyDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumCardinalityKeyInstance) :
    minimumCardinalityKeyDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCardinalityKeyFeasible i := by
  simp [minimumCardinalityKeyDec, bitDecode_bitEncode]

/-- A feasible key can be checked by enumerating the subsets of the attributes. -/
private theorem feasible_iff (i : MinimumCardinalityKeyInstance) :
    MinimumCardinalityKeyFeasible i ↔
      ∃ K ∈ (Finset.univ : Finset (Finset (Fin i.1))), K.card ≤ i.2.2 ∧
        Cslib.Databases.IsSuperkey (deps i) K := by
  simp [MinimumCardinalityKeyFeasible]

/-- `attrs` keeps only the names below `n`. -/
example : attrs 3 [0, 2, 7] = {0, 2} := by decide

/-- Under `0 → {1, 2}` the single attribute `0` is a key, and the decision problem accepts the
bound `1`. -/
example : minimumCardinalityKeyDec (bitEncode ((3, [([0], [1, 2])], 1) :
    MinimumCardinalityKeyInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {0}, by decide, by decide⟩

/-- Under `0 → 1` on three attributes, every key contains `0` and `2`: no key has one
attribute, and the decision problem rejects the bound `1`. -/
example : WellFormed ((3, [([0], [1])], 1) : MinimumCardinalityKeyInstance) ∧
    minimumCardinalityKeyDec (bitEncode ((3, [([0], [1])], 1) :
      MinimumCardinalityKeyInstance)) = false := by
  have h : ¬ MinimumCardinalityKeyFeasible ((3, [([0], [1])], 1) :
      MinimumCardinalityKeyInstance) := by
    rw [feasible_iff]; decide
  exact ⟨by unfold WellFormed; decide, by simp [minimumCardinalityKeyDec, bitDecode_bitEncode, h]⟩

/-- With bound `0` the empty set is a key of the empty scheme, but the bound must be positive.
-/
example : MinimumCardinalityKeyFeasible ((0, [], 0) : MinimumCardinalityKeyInstance) ∧
    ¬ WellFormed ((0, [], 0) : MinimumCardinalityKeyInstance) :=
  ⟨⟨∅, le_rfl, by decide⟩, by unfold WellFormed; decide⟩

/-- A dependency naming the attribute `5` is malformed; `attrs` drops it, so `{0}` is still a
key. -/
example : MinimumCardinalityKeyFeasible ((2, [([0], [1, 5])], 1) :
      MinimumCardinalityKeyInstance) ∧
    minimumCardinalityKeyDec (bitEncode ((2, [([0], [1, 5])], 1) :
      MinimumCardinalityKeyInstance)) = false := by
  have hw : ¬ WellFormed ((2, [([0], [1, 5])], 1) : MinimumCardinalityKeyInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨{0}, by decide, by decide⟩,
    by simp [minimumCardinalityKeyDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumCardinalityKeyDec [true] = false := by
  have h : bitDecode (α := MinimumCardinalityKeyInstance) [true] = none := rfl
  simp [minimumCardinalityKeyDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCardinalityKey
