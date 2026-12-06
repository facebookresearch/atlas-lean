/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FiniteFieldSubsetSumDefs

namespace MetaMathlibExt.Complexity.NPComplete.FiniteFieldSubsetSum

open Matrix
open DecodingOfLinearCodes (DecodingOfLinearCodesInstance DecodingOfLinearCodesFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The unit vectors `10, 01`, the target `11` and the bound `K`. -/
private abbrev units (K : ℕ) : DecodingOfLinearCodesInstance :=
  ([[true, false], [false, true]], [true, true], K)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : DecodingOfLinearCodesInstance) :
    finiteFieldSubsetSumDec (bitEncode i) = true ↔
      WellFormed i ∧ DecodingOfLinearCodesFeasible i := by
  simp [finiteFieldSubsetSumDec, bitDecode_bitEncode]

/-- Both unit vectors sum to `11`. -/
private theorem units2_feasible : DecodingOfLinearCodesFeasible (units 2) :=
  ⟨fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the unit vectors with bound `2`. -/
example : finiteFieldSubsetSumDec (bitEncode (units 2)) = true := by
  have hw : WellFormed (units 2) := by unfold WellFormed DecodingOfLinearCodes.WellFormed; decide
  simp [finiteFieldSubsetSumDec, bitDecode_bitEncode, hw, units2_feasible]

/-- A single unit vector is not `11`. -/
private theorem units1_infeasible : ¬ DecodingOfLinearCodesFeasible (units 1) := by
  rintro ⟨x, hw, hx⟩
  have key : ∀ x : Fin 2 → ZMod 2, hammingNorm x ≤ 1 →
      x ᵥ* DecodingOfLinearCodes.coeffMatrix (units 1) ≠
        DecodingOfLinearCodes.target (units 1) := by
    decide
  exact key x hw hx

/-- The decision problem rejects the well-formed unit vectors with bound `1`. -/
example : WellFormed (units 1) ∧ finiteFieldSubsetSumDec (bitEncode (units 1)) = false := by
  refine ⟨by unfold WellFormed DecodingOfLinearCodes.WellFormed; decide, ?_⟩
  simp [finiteFieldSubsetSumDec, bitDecode_bitEncode, units1_infeasible]

/-- The parent accepts a target equal to a generator, but the restriction requires the generators
and the target to be distinct. -/
example : DecodingOfLinearCodes.WellFormed (([[true]], [true], 1) : DecodingOfLinearCodesInstance) ∧
    DecodingOfLinearCodesFeasible (([[true]], [true], 1) : DecodingOfLinearCodesInstance) ∧
    finiteFieldSubsetSumDec
      (bitEncode (([[true]], [true], 1) : DecodingOfLinearCodesInstance)) = false := by
  have hw : ¬ WellFormed (([[true]], [true], 1) : DecodingOfLinearCodesInstance) :=
    fun h => absurd h.2.2 (by decide)
  exact ⟨by unfold DecodingOfLinearCodes.WellFormed; decide, ⟨fun _ => 1, by decide, by decide⟩,
    by simp [finiteFieldSubsetSumDec, bitDecode_bitEncode, hw]⟩

/-- The restriction also requires a nonempty word: the empty target is rejected. -/
example : ¬ WellFormed (([], [], 1) : DecodingOfLinearCodesInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : finiteFieldSubsetSumDec [true] = false := by
  have h : bitDecode (α := DecodingOfLinearCodesInstance) [true] = none := rfl
  simp [finiteFieldSubsetSumDec, h]

end MetaMathlibExt.Complexity.NPComplete.FiniteFieldSubsetSum
