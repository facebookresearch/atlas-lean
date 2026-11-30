/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressionsDefs

namespace MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressions

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : SatisfiabilityOfBooleanExpressionsInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : SatisfiabilityOfBooleanExpressionsInstance) :
    satisfiabilityOfBooleanExpressionsDec (bitEncode i) = true ↔
      WellFormed i ∧ SatisfiabilityOfBooleanExpressionsFeasible i := by
  simp [satisfiabilityOfBooleanExpressionsDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : SatisfiabilityOfBooleanExpressionsInstance)
    (h : ¬ WellFormed i) : satisfiabilityOfBooleanExpressionsDec (bitEncode i) = false := by
  simp [satisfiabilityOfBooleanExpressionsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : satisfiabilityOfBooleanExpressionsDec [true] = false := by
  have h : bitDecode (α := SatisfiabilityOfBooleanExpressionsInstance) [true] = none := rfl
  simp [satisfiabilityOfBooleanExpressionsDec, h]

open BoolExpr

/-- A connective's value at `(p, q)` is bit `2p + q` of its code: `8` is `∧`, `14` is `∨`, and
`6` is exclusive or. -/
example : connective 8 true true = true ∧ connective 8 true false = false ∧
    connective 14 false true = true ∧ connective 14 false false = false ∧
      connective 6 true true = false ∧ connective 6 true false = true := by decide

/-- The reader pushes a variable for `(0, x)`, combines the top two expressions in written order
for `(1, c)`, and fails on an underflow or an unknown token kind. -/
example : pushToken (some []) (0, 3) = some [var 3] := rfl

example : pushToken (some [var 1, var 0]) (1, 8) = some [bin 8 (var 0) (var 1)] := rfl

example : pushToken (some [var 0]) (1, 8) = none := rfl

example : pushToken (some []) (2, 0) = none := rfl

/-- A token list parses when exactly one expression is left. -/
example : parse [(0, 0), (0, 1), (1, 8)] = some (bin 8 (var 0) (var 1)) := rfl

example : parse [(0, 0), (0, 1)] = none := rfl

/-- `u₀ ∧ u₁` over the connectives `{∧}` is satisfied by making both true. -/
example : satisfiabilityOfBooleanExpressionsDec (enc (2, [8], [(0, 0), (0, 1), (1, 8)])) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, _, rfl, fun _ => true, by decide⟩

/-- `u₀ ∧ u₀` with the connective `6` (exclusive or) is never true. -/
example : ¬ SatisfiabilityOfBooleanExpressionsFeasible (1, [6], [(0, 0), (0, 0), (1, 6)]) := by
  rintro ⟨E, hE, σ, h⟩
  simp only [parse, List.foldl, pushToken, Option.some.injEq] at hE
  subst hE
  revert h
  simp only [BoolExpr.eval]
  cases σ 0 <;> decide

/-- A connective that is not in `B` is malformed, so the instance is rejected. -/
example : satisfiabilityOfBooleanExpressionsDec (enc (2, [14], [(0, 0), (0, 1), (1, 8)])) =
    false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressions
