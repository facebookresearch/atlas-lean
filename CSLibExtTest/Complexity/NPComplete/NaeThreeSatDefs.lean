/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NaeThreeSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.NaeThreeSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : NaeThreeSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : NaeThreeSatInstance) :
    naeThreeSatDec (bitEncode i) = true ↔
      WellFormed i ∧ NaeThreeSatFeasible i := by
  simp [naeThreeSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : NaeThreeSatInstance)
    (h : ¬ WellFormed i) : naeThreeSatDec (bitEncode i) = false := by
  simp [naeThreeSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : naeThreeSatDec [true] = false := by
  have h : bitDecode (α := NaeThreeSatInstance) [true] = none := rfl
  simp [naeThreeSatDec, h]

open Cslib.Logic.LegacyPL

/-- `NAE(x₀, x₁, x₁)` holds with `x₀ = true`, `x₁ = false`: one literal true, one false. -/
example : naeThreeSatDec (enc (2, [[(0, true), (1, true), (1, true)]])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true, false], rfl, by
    unfold CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

/-- `NAE(x₀, x₀, x₀)` is not satisfiable: the three literals always agree. -/
example : ¬ NaeThreeSatFeasible (1, [[(0, true), (0, true), (0, true)]]) := by
  rintro ⟨a, ha, h⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp ha
  have := h _ (List.mem_singleton_self _)
  revert this
  unfold CNFClause.Satisfies CNFLiteral.Satisfies
  cases b <;> decide

/-- A clause of two literals is malformed, so the instance is rejected. -/
example : naeThreeSatDec (enc (2, [[(0, true), (1, true)]])) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.NaeThreeSat
