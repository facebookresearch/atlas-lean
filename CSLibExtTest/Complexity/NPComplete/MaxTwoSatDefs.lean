/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxTwoSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaxTwoSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MaxTwoSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MaxTwoSatInstance) :
    maxTwoSatDec (bitEncode i) = true ↔
      WellFormed i ∧ MaxTwoSatFeasible i := by
  simp [maxTwoSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MaxTwoSatInstance)
    (h : ¬ WellFormed i) : maxTwoSatDec (bitEncode i) = false := by
  simp [maxTwoSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : maxTwoSatDec [true] = false := by
  have h : bitDecode (α := MaxTwoSatInstance) [true] = none := rfl
  simp [maxTwoSatDec, h]

open Cslib.Logic.LegacyPL

/-- `x₀ ∨ x₁` and `¬x₀`: both clauses hold with `x₀ = false`, `x₁ = true`. -/
example : maxTwoSatDec (enc (2, [[(0, true), (1, true)], [(0, false)]], 2)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [false, true], rfl,
    [[(0, true), (1, true)], [(0, false)]], by decide, by decide,
    by unfold CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

/-- A clause of three literals is malformed, so the instance is rejected. -/
example : maxTwoSatDec (enc (3, [[(0, true), (1, true), (2, true)]], 1)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MaxTwoSat
