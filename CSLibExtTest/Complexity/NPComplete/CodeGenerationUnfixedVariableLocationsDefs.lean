/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One instruction whose target is the one variable, short range `B`, memory size `M`. -/
private abbrev oneJump (B M : ℕ) : CodeGenerationUnfixedVariableLocationsInstance :=
  (1, [(1, 0)], B, M)

example (i : CodeGenerationUnfixedVariableLocationsInstance) :
    codeGenerationUnfixedVariableLocationsDec (bitEncode i) = true ↔
      WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFeasible i := by
  simp [codeGenerationUnfixedVariableLocationsDec, bitDecode_bitEncode]

/-- The target `(1, 0)` of the instruction is the location of variable `0`. -/
example : targetLocation (oneJump 1 3) (Sum.elim (fun _ => 1) (fun _ => 3)) ⟨0, by decide⟩ = 3 :=
  rfl

/-- With `B = 1` no one-byte instruction fits, but a two-byte one does: the instruction at `1`,
its second byte at `2`, and the variable at `3`. -/
private theorem oneJump_three_feasible :
    CodeGenerationUnfixedVariableLocationsFeasible (oneJump 1 3) := by
  refine ⟨Sum.elim (fun _ => 1) (fun _ => 3), by decide, by decide, by decide, fun x => ?_⟩
  fin_cases x
  refine Or.inr ⟨by decide, ?_⟩
  rintro ⟨y, hy⟩
  rcases y with y | y <;> simp at hy

/-- With `M = 2` the two-byte instruction leaves no room for the variable, and `B = 1` rules
out a one-byte instruction. -/
private theorem oneJump_two_infeasible :
    ¬ CodeGenerationUnfixedVariableLocationsFeasible (oneJump 1 2) := by
  rintro ⟨f, hb, hinj, -, h⟩
  have h1 := hb (Sum.inl ⟨0, by decide⟩)
  have h2 := hb (Sum.inr ⟨0, by decide⟩)
  have hne : f (Sum.inl ⟨0, by decide⟩) ≠ f (Sum.inr ⟨0, by decide⟩) := fun e =>
    absurd (hinj e) (by simp)
  change (1 ≤ _ ∧ _ ≤ 2) at h1
  change (1 ≤ _ ∧ _ ≤ 2) at h2
  rcases h ⟨0, by decide⟩ with h3 | ⟨h4, h5⟩
  · change ((f _ : ℤ) - f (Sum.inr ⟨0, by decide⟩)).natAbs < 1 at h3
    omega
  · exact h5 ⟨Sum.inr ⟨0, by decide⟩, by change _ ≤ 2 at h4; omega⟩

/-- With `B = 2` a one-byte instruction next to the variable fits in two bytes. -/
example : CodeGenerationUnfixedVariableLocationsFeasible (oneJump 2 2) :=
  ⟨Sum.elim (fun _ => 1) (fun _ => 2), by decide, by decide, by decide,
    fun x => by fin_cases x; exact Or.inl (by decide)⟩

/-- The decision problem accepts the encoding of `oneJump 1 3`. -/
example : codeGenerationUnfixedVariableLocationsDec (bitEncode (oneJump 1 3)) = true := by
  have hw : WellFormed (oneJump 1 3) := by unfold WellFormed; decide
  simp [codeGenerationUnfixedVariableLocationsDec, bitDecode_bitEncode, hw,
    oneJump_three_feasible]

/-- It rejects the encoding of the well-formed instance `oneJump 1 2`. -/
example : WellFormed (oneJump 1 2) ∧
    codeGenerationUnfixedVariableLocationsDec (bitEncode (oneJump 1 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [codeGenerationUnfixedVariableLocationsDec, bitDecode_bitEncode, oneJump_two_infeasible]

/-- Malformed: a target naming a missing instruction or variable, a tag other than `0` and
`1`, or `B = 0`. -/
example : ¬ WellFormed ((1, [(0, 1)], 1, 3) : CodeGenerationUnfixedVariableLocationsInstance) ∧
    ¬ WellFormed ((1, [(1, 1)], 1, 3) : CodeGenerationUnfixedVariableLocationsInstance) ∧
    ¬ WellFormed ((1, [(2, 0)], 1, 3) : CodeGenerationUnfixedVariableLocationsInstance) ∧
    ¬ WellFormed ((1, [(1, 0)], 0, 3) : CodeGenerationUnfixedVariableLocationsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : codeGenerationUnfixedVariableLocationsDec [true] = false := by
  have h : bitDecode (α := CodeGenerationUnfixedVariableLocationsInstance) [true] = none := rfl
  simp [codeGenerationUnfixedVariableLocationsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations
