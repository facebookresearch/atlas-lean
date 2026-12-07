/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinTwoSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinTwoSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MinTwoSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MinTwoSatInstance) :
    minTwoSatDec (bitEncode i) = true ↔
      WellFormed i ∧ MinTwoSatFeasible i := by
  simp [minTwoSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MinTwoSatInstance)
    (h : ¬ WellFormed i) : minTwoSatDec (bitEncode i) = false := by
  simp [minTwoSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : minTwoSatDec [true] = false := by
  have h : bitDecode (α := MinTwoSatInstance) [true] = none := rfl
  simp [minTwoSatDec, h]

open Cslib.Logic.LegacyPL

/-- `x₀` and `¬x₀`: exactly one clause is satisfied, within `K = 1`. -/
example : minTwoSatDec (enc (1, [[(0, true)], [(0, false)]], 1)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true], rfl, {0}, by decide, by decide,
    by unfold CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

/-- The empty clause is never satisfied, so it does not count against `K = 0`. -/
example : MinTwoSatFeasible (0, [[]], 0) :=
  ⟨[], rfl, ∅, by decide, by decide, by simp [CNFClause.Satisfies]⟩

/-- A clause of three literals is malformed, so the instance is rejected. -/
example : minTwoSatDec (enc (3, [[(0, true), (1, true), (2, true)]], 1)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MinTwoSat
