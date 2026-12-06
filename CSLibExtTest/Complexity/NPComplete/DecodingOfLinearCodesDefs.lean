/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesDefs

namespace MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

open Matrix
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : DecodingOfLinearCodesInstance) :
    decodingOfLinearCodesDec (bitEncode i) = true ↔
      WellFormed i ∧ DecodingOfLinearCodesFeasible i := by
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode]

/-- The single generator `1` produces the word `1` from one nonzero coefficient. -/
private theorem one_feasible :
    DecodingOfLinearCodesFeasible (([[true]], [true], 1) : DecodingOfLinearCodesInstance) :=
  ⟨fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the word `1` with weight bound `1`. -/
example : decodingOfLinearCodesDec
    (bitEncode (([[true]], [true], 1) : DecodingOfLinearCodesInstance)) = true := by
  have hw : WellFormed (([[true]], [true], 1) : DecodingOfLinearCodesInstance) := by
    unfold WellFormed; decide
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode, hw, one_feasible]

/-- The code spanned by `11` does not contain `10`. -/
private theorem not_in_code :
    ¬ DecodingOfLinearCodesFeasible (([[true, true]], [true, false], 1) :
      DecodingOfLinearCodesInstance) := by
  rintro ⟨x, -, hx⟩
  have h0 := congrFun hx ⟨0, by decide⟩
  have h1 := congrFun hx ⟨1, by decide⟩
  simp [vecMul, dotProduct, coeffMatrix, target] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The decision problem rejects the well-formed word outside the code. -/
example : WellFormed (([[true, true]], [true, false], 1) : DecodingOfLinearCodesInstance) ∧
    decodingOfLinearCodesDec (bitEncode (([[true, true]], [true, false], 1) :
      DecodingOfLinearCodesInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [decodingOfLinearCodesDec, bitDecode_bitEncode, not_in_code]

/-- Entries past the word length are ignored, so the long row still produces `1`. -/
private theorem long_row_feasible :
    DecodingOfLinearCodesFeasible (([[true, false]], [true], 1) :
      DecodingOfLinearCodesInstance) :=
  ⟨fun _ => 1, by decide, by decide⟩

/-- Well-formedness requires rows as long as the word, so the decision problem rejects it. -/
example : ¬ WellFormed (([[true, false]], [true], 1) : DecodingOfLinearCodesInstance) ∧
    decodingOfLinearCodesDec
      (bitEncode (([[true, false]], [true], 1) : DecodingOfLinearCodesInstance)) = false := by
  have hw : ¬ WellFormed (([[true, false]], [true], 1) : DecodingOfLinearCodesInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [decodingOfLinearCodesDec, bitDecode_bitEncode, hw]⟩

/-- The zero word decodes with weight `0`, yet the weight bound `0` is malformed. -/
example : DecodingOfLinearCodesFeasible (([[true]], [false], 0) : DecodingOfLinearCodesInstance) ∧
    ¬ WellFormed (([[true]], [false], 0) : DecodingOfLinearCodesInstance) :=
  ⟨⟨fun _ => 0, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : decodingOfLinearCodesDec [true] = false := by
  have h : bitDecode (α := DecodingOfLinearCodesInstance) [true] = none := rfl
  simp [decodingOfLinearCodesDec, h]

end MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
