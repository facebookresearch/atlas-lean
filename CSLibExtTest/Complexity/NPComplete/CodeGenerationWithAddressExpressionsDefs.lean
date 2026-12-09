/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One instruction whose address expression is the constant `5`, with bounds `B = 1`, `C` and
`M = 1`. -/
private abbrev constFive (C : ℕ) : CodeGenerationWithAddressExpressionsInstance :=
  ([(3, 0, 5)], 1, C, 1)

example (i : CodeGenerationWithAddressExpressionsInstance) :
    codeGenerationWithAddressExpressionsDec (bitEncode i) = true ↔
      WellFormed i ∧ CodeGenerationWithAddressExpressionsFeasible i := by
  simp [codeGenerationWithAddressExpressionsDec, bitDecode_bitEncode]

/-- With one instruction at address `1`, the expression `I₀ - 2` evaluates to `-1`, not `0`. -/
example : addressValue [(2, 0, 2)] (fun _ => 1) ⟨0, by decide⟩ = -1 := by decide

/-- `I₀ + 3` evaluates to `4` and `I₀` to `1`. -/
example : addressValue [(1, 0, 3)] (fun _ => 1) ⟨0, by decide⟩ = 4 ∧
    addressValue [(0, 0, 0)] (fun _ => 1) ⟨0, by decide⟩ = 1 := by decide

/-- With `C = 5` the forward jump from `1` to `5`, a difference of `-4`, is short. -/
private theorem constFive_five_feasible :
    CodeGenerationWithAddressExpressionsFeasible (constFive 5) :=
  ⟨fun _ => 1, by decide, by decide, by decide, fun x => by fin_cases x; exact Or.inl (by decide)⟩

/-- With `C = 4` the difference `-4` is not short, and one byte of memory leaves no room for a
two-byte instruction. -/
private theorem constFive_four_infeasible :
    ¬ CodeGenerationWithAddressExpressionsFeasible (constFive 4) := by
  rintro ⟨f, hb, -, -, h⟩
  have h1 := hb ⟨0, by decide⟩
  change (1 ≤ _ ∧ _ ≤ 1) at h1
  have hv : addressValue [(3, 0, 5)] f ⟨0, by decide⟩ = 5 := rfl
  rcases h ⟨0, by decide⟩ with ⟨h2, -⟩ | ⟨h3, -⟩
  · change -((4 : ℕ) : ℤ) < (f _ : ℤ) - addressValue [(3, 0, 5)] f _ at h2
    rw [hv] at h2
    omega
  · change _ ≤ 1 at h3
    omega

/-- The decision problem accepts the encoding of `constFive 5`. -/
example : codeGenerationWithAddressExpressionsDec (bitEncode (constFive 5)) = true := by
  have hw : WellFormed (constFive 5) := by unfold WellFormed IsAddressExpr; decide
  simp [codeGenerationWithAddressExpressionsDec, bitDecode_bitEncode, hw, constFive_five_feasible]

/-- It rejects the encoding of the well-formed instance `constFive 4`. -/
example : WellFormed (constFive 4) ∧
    codeGenerationWithAddressExpressionsDec (bitEncode (constFive 4)) = false := by
  refine ⟨by unfold WellFormed IsAddressExpr; decide, ?_⟩
  simp [codeGenerationWithAddressExpressionsDec, bitDecode_bitEncode, constFive_four_infeasible]

/-- Malformed expressions: `I₀ + 0`, `I₁` among one instruction, the constant `0`, tag `4`. -/
example : ¬ IsAddressExpr 1 (1, 0, 0) ∧ ¬ IsAddressExpr 1 (0, 1, 0) ∧
    ¬ IsAddressExpr 1 (3, 0, 0) ∧ ¬ IsAddressExpr 1 (4, 0, 1) := by
  unfold IsAddressExpr; decide

/-- Malformed: a bound `0`. -/
example : ¬ WellFormed (([(3, 0, 5)], 0, 5, 1) : CodeGenerationWithAddressExpressionsInstance) := by
  unfold WellFormed IsAddressExpr; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : codeGenerationWithAddressExpressionsDec [true] = false := by
  have h : bitDecode (α := CodeGenerationWithAddressExpressionsInstance) [true] = none := rfl
  simp [codeGenerationWithAddressExpressionsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions
