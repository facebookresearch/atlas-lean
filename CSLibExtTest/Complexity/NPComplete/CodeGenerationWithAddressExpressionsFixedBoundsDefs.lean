/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBoundsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions
  (CodeGenerationWithAddressExpressionsFeasible addressValue IsAddressExpr)

/-- One instruction whose address expression is the constant `k`, in one byte of memory. -/
private abbrev const (k : ℕ) : CodeGenerationWithAddressExpressionsFixedBoundsInstance :=
  ([(3, 0, k)], 1)

example (i : CodeGenerationWithAddressExpressionsFixedBoundsInstance) :
    codeGenerationWithAddressExpressionsFixedBoundsDec (bitEncode i) = true ↔
      WellFormed i ∧ CodeGenerationWithAddressExpressionsFixedBoundsFeasible i := by
  simp [codeGenerationWithAddressExpressionsFixedBoundsDec, bitDecode_bitEncode]

/-- The fixed bounds are `B = 128` and `C = 127`. -/
example : withBounds (const 5) = ([(3, 0, 5)], 128, 127, 1) := rfl

/-- A forward jump from `1` to `127`, a difference of `-126`, is short. -/
private theorem const_short_feasible :
    CodeGenerationWithAddressExpressionsFixedBoundsFeasible (const 127) :=
  ⟨fun _ => 1, by decide, by decide, by decide, fun x => by fin_cases x; exact Or.inl (by decide)⟩

/-- A jump from `1` to `128`, a difference of `-127`, is not short, and one byte of memory has
no room for a two-byte instruction. -/
private theorem const_long_infeasible :
    ¬ CodeGenerationWithAddressExpressionsFixedBoundsFeasible (const 128) := by
  rintro ⟨f, hb, -, -, h⟩
  have h1 := hb ⟨0, by decide⟩
  change (1 ≤ _ ∧ _ ≤ 1) at h1
  rcases h ⟨0, by decide⟩ with ⟨h2, -⟩ | ⟨h3, -⟩
  · change -((127 : ℕ) : ℤ) < (f ⟨0, by decide⟩ : ℤ) - 128 at h2
    omega
  · change _ ≤ 1 at h3
    omega

/-- The decision problem accepts the encoding of `const 127`. -/
example : codeGenerationWithAddressExpressionsFixedBoundsDec (bitEncode (const 127)) = true := by
  have hw : WellFormed (const 127) := by
    unfold WellFormed CodeGenerationWithAddressExpressions.WellFormed IsAddressExpr withBounds
    decide
  simp [codeGenerationWithAddressExpressionsFixedBoundsDec, bitDecode_bitEncode, hw,
    const_short_feasible]

/-- It rejects the encoding of the well-formed instance `const 128`. -/
example : WellFormed (const 128) ∧
    codeGenerationWithAddressExpressionsFixedBoundsDec (bitEncode (const 128)) = false := by
  refine ⟨by
    unfold WellFormed CodeGenerationWithAddressExpressions.WellFormed IsAddressExpr withBounds
    decide, ?_⟩
  simp [codeGenerationWithAddressExpressionsFixedBoundsDec, bitDecode_bitEncode,
    const_long_infeasible]

/-- Malformed: the constant `0`, or memory size `0`. -/
example : ¬ WellFormed (const 0) ∧
    ¬ WellFormed (([(3, 0, 5)], 0) : CodeGenerationWithAddressExpressionsFixedBoundsInstance) := by
  unfold WellFormed CodeGenerationWithAddressExpressions.WellFormed IsAddressExpr withBounds
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : codeGenerationWithAddressExpressionsFixedBoundsDec [true] = false := by
  have h : bitDecode (α := CodeGenerationWithAddressExpressionsFixedBoundsInstance) [true] =
    none := rfl
  simp [codeGenerationWithAddressExpressionsFixedBoundsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds
