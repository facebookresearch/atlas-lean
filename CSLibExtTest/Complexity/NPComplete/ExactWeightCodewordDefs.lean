/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ExactWeightCodewordDefs

namespace MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword

open Matrix
open DecodingOfLinearCodes (DecodingOfLinearCodesInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two equal generators `11, 11`, the zero word of length `2`, and the weight `K`. -/
private abbrev twin (K : ℕ) : DecodingOfLinearCodesInstance :=
  ([[true, true], [true, true]], [false, false], K)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : DecodingOfLinearCodesInstance) :
    exactWeightCodewordDec (bitEncode i) = true ↔
      WellFormed i ∧ ExactWeightCodewordFeasible i := by
  simp [exactWeightCodewordDec, bitDecode_bitEncode]

/-- Both coefficients `1` cancel the twin generators with weight exactly `2`. -/
private theorem twin2_feasible : ExactWeightCodewordFeasible (twin 2) :=
  ⟨fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the twins with weight `2`. -/
example : exactWeightCodewordDec (bitEncode (twin 2)) = true := by
  have hw : WellFormed (twin 2) := by unfold WellFormed DecodingOfLinearCodes.WellFormed; decide
  simp [exactWeightCodewordDec, bitDecode_bitEncode, hw, twin2_feasible]

/-- The weight is exact: one coefficient `1` leaves `11`, so weight `1` is impossible, although
weight `2` works. -/
private theorem twin1_infeasible : ¬ ExactWeightCodewordFeasible (twin 1) := by
  rintro ⟨x, hw, hx⟩
  have key : ∀ x : Fin 2 → ZMod 2, hammingNorm x = 1 →
      x ᵥ* DecodingOfLinearCodes.coeffMatrix (twin 1) ≠ DecodingOfLinearCodes.target (twin 1) := by
    decide
  exact key x hw hx

/-- The decision problem rejects the well-formed twins with weight `1`. -/
example : WellFormed (twin 1) ∧ exactWeightCodewordDec (bitEncode (twin 1)) = false := by
  refine ⟨by unfold WellFormed DecodingOfLinearCodes.WellFormed; decide, ?_⟩
  simp [exactWeightCodewordDec, bitDecode_bitEncode, twin1_infeasible]

/-- A nonzero target is reachable with weight `1` and well formed for decoding, but this problem
asks for codewords: the target must be zero. -/
example : DecodingOfLinearCodes.WellFormed (([[true]], [true], 1) : DecodingOfLinearCodesInstance) ∧
    ExactWeightCodewordFeasible (([[true]], [true], 1) : DecodingOfLinearCodesInstance) ∧
    exactWeightCodewordDec
      (bitEncode (([[true]], [true], 1) : DecodingOfLinearCodesInstance)) = false := by
  have hw : ¬ WellFormed (([[true]], [true], 1) : DecodingOfLinearCodesInstance) :=
    fun h => absurd h.2 (by decide)
  exact ⟨by unfold DecodingOfLinearCodes.WellFormed; decide, ⟨fun _ => 1, by decide, by decide⟩,
    by simp [exactWeightCodewordDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: weight `0`, inherited from the decoding problem's bound. -/
example : ¬ WellFormed (twin 0) := fun h => absurd h.1.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : exactWeightCodewordDec [true] = false := by
  have h : bitDecode (α := DecodingOfLinearCodesInstance) [true] = none := rfl
  simp [exactWeightCodewordDec, h]

end MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword
