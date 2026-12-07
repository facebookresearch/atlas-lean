/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FiniteGroupEquationSatisfiabilityDefs
import Mathlib.Data.ZMod.Defs

namespace MetaMathlibExt.Complexity.NPComplete.FiniteGroupEquationSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The group `ℤ/2` written multiplicatively, with its elements numbered `0` and `1`. -/
private abbrev G := Multiplicative (ZMod 2)

private abbrev e : Fin 2 ≃ G := Multiplicative.ofAdd

private theorem accepts_encoding (i : FiniteGroupEquationSatisfiabilityInstance) :
    finiteGroupEquationSatisfiabilityDec e (bitEncode i) = true ↔
      WellFormed 2 i ∧ FiniteGroupEquationSatisfiabilityFeasible e i := by
  simp [finiteGroupEquationSatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : FiniteGroupEquationSatisfiabilityInstance)
    (h : ¬ WellFormed 2 i) : finiteGroupEquationSatisfiabilityDec e (bitEncode i) = false := by
  simp [finiteGroupEquationSatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : finiteGroupEquationSatisfiabilityDec e [true] = false := by
  have h : bitDecode (α := FiniteGroupEquationSatisfiabilityInstance) [true] = none := rfl
  simp [finiteGroupEquationSatisfiabilityDec, h]

/-- Token kinds: `(0, c)` is the constant `e c`, `(1, x)` is `σ x`, and `(2, x)` is
`(σ x)⁻¹`. -/
example (σ : ℕ → G) : tokenValue e σ (0, 1) = e 1 ∧ tokenValue e σ (1, 3) = σ 3 ∧
    tokenValue e σ (2, 3) = (σ 3)⁻¹ := by
  simp [tokenValue]

/-- `g₁ · x = 1` is solved by `x = g₁` (`g₁` is its own inverse). -/
example : finiteGroupEquationSatisfiabilityDec e (bitEncode [(0, 1), (1, 0)]) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => e 1, by
    simp [tokenValue]; decide⟩

/-- The word `g₁` alone is not the identity, whatever the variables. -/
example : ¬ FiniteGroupEquationSatisfiabilityFeasible e [(0, 1)] := by
  rintro ⟨σ, h⟩
  revert h
  simp [tokenValue]
  decide

/-- A constant index outside the group is malformed, so the instance is rejected. -/
example : finiteGroupEquationSatisfiabilityDec e (bitEncode [(0, 2)]) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.FiniteGroupEquationSatisfiability
