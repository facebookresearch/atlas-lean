/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : ConsistentTwoTermDNFInstance) :
    consistentTwoTermDNFDec (bitEncode i) = true ↔
      WellFormed i ∧ ConsistentTwoTermDNFFeasible i := by
  simp [consistentTwoTermDNFDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ConsistentTwoTermDNFInstance)
    (h : ¬ WellFormed i) : consistentTwoTermDNFDec (bitEncode i) = false := by
  simp [consistentTwoTermDNFDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : consistentTwoTermDNFDec [true] = false := by
  have h : bitDecode (α := ConsistentTwoTermDNFInstance) [true] = none := rfl
  simp [consistentTwoTermDNFDec, h]

open MetaMathlibExt.Complexity.KeyTheorems.KarpLuby (dnfSat)

/-- Entry `k` of an example is `x_k`; entries past the end read as false. -/
example : assignment [true] 0 = true ∧ assignment [true] 5 = false := ⟨rfl, rfl⟩

/-- The one-term formula `x₀` separates the positive example `(1)` from the negative `(0)`. -/
example : consistentTwoTermDNFDec (bitEncode (1, [[true]], [[false]])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [[(0, true)]], by decide, by decide,
    by unfold dnfSat assignment; decide, by unfold dnfSat assignment; decide⟩

/-- The same vector cannot be both a positive and a negative example. -/
example : ¬ ConsistentTwoTermDNFFeasible (1, [[true]], [[true]]) := by
  rintro ⟨φ, -, -, hpos, hneg⟩
  exact hneg [true] (by simp) (hpos [true] (by simp))

/-- An example of the wrong length is malformed, so the instance is rejected. -/
example : consistentTwoTermDNFDec (bitEncode (1, [[true, true]], [[false]])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF
