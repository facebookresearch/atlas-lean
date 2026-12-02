/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaxSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MaxSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MaxSatInstance) :
    maxSatDec (bitEncode i) = true ↔
      WellFormed i ∧ MaxSatFeasible i := by
  simp [maxSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MaxSatInstance)
    (h : ¬ WellFormed i) : maxSatDec (bitEncode i) = false := by
  simp [maxSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : maxSatDec [true] = false := by
  have h : bitDecode (α := MaxSatInstance) [true] = none := rfl
  simp [maxSatDec, h]

open Cslib.Logic.LegacyPL

/-- `x₀` and `¬x₀`: one of the two clauses can be satisfied (`K = 1`). -/
example : maxSatDec (enc (1, [[(0, true)], [(0, false)]], 1)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true], rfl, [[(0, true)]], by decide,
    by decide, by unfold CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

/-- Clauses count with multiplicity: a repeated clause counts twice. -/
example : MaxSatFeasible (1, [[(0, true)], [(0, true)]], 2) :=
  ⟨[true], rfl, [[(0, true)], [(0, true)]], by decide, by decide,
    by unfold CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

/-- A literal on a variable beyond `n` is malformed, so the instance is rejected. -/
example : maxSatDec (enc (1, [[(1, true)]], 1)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MaxSat
