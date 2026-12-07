/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomialDefs
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomial

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : NonDivisibilityOfProductPolynomialInstance) :
    nonDivisibilityOfProductPolynomialDec (bitEncode i) = true ↔
      WellFormed i ∧ NonDivisibilityOfProductPolynomialFeasible i := by
  simp [nonDivisibilityOfProductPolynomialDec, bitDecode_bitEncode]

/-- The polynomial `1`: one term `1 · z⁰`. -/
private abbrev one : List ((ℕ × ℕ) × ℕ) := [((1, 0), 0)]

/-- The polynomial `z - 1`: terms `1 · z¹` and `(-1) · z⁰`. -/
private abbrev zSubOne : List ((ℕ × ℕ) × ℕ) := [((1, 0), 1), ((0, 1), 0)]

/-- `z - 1` does not divide `1`: evaluating at `1` would give `1 = 0`. -/
private theorem one_feasible : NonDivisibilityOfProductPolynomialFeasible ([one], 1) := by
  rintro ⟨q, hq⟩
  have := congrArg (Polynomial.eval 1) hq
  simp [sparsePoly] at this

/-- `z - 1` divides itself. -/
private theorem zSubOne_infeasible :
    ¬ NonDivisibilityOfProductPolynomialFeasible ([zSubOne], 1) := by
  intro h
  exact h ⟨1, by simp [sparsePoly]; ring⟩

/-- The decision problem accepts the encoding of `([1], 1)`. -/
example : nonDivisibilityOfProductPolynomialDec
    (bitEncode (([one], 1) : NonDivisibilityOfProductPolynomialInstance)) = true := by
  have hw : WellFormed (([one], 1) : NonDivisibilityOfProductPolynomialInstance) := by
    unfold WellFormed; decide
  simp [nonDivisibilityOfProductPolynomialDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed instance `([z - 1], 1)`. -/
example : WellFormed (([zSubOne], 1) : NonDivisibilityOfProductPolynomialInstance) ∧
    nonDivisibilityOfProductPolynomialDec
      (bitEncode (([zSubOne], 1) : NonDivisibilityOfProductPolynomialInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [nonDivisibilityOfProductPolynomialDec, bitDecode_bitEncode, zSubOne_infeasible]

/-- Convention: coefficients are `(positive part, negative part)` pairs and repeated exponents
add up: `[(1, 1), (1, 1)]` with coefficient pairs `(1, 0)` is `2 z`. -/
example : sparsePoly [((1, 0), 1), ((1, 0), 1)] = 2 * Polynomial.X := by
  simp [sparsePoly]; ring

/-- The empty product is `1`. -/
example : (([] : List (List ((ℕ × ℕ) × ℕ))).map sparsePoly).prod = 1 := rfl

/-- Malformed: `N = 0`, where `z⁰ - 1 = 0` divides only `0`. The feasibility predicate alone
accepts the product `1`. -/
example : NonDivisibilityOfProductPolynomialFeasible ([one], 0) ∧
    ¬ WellFormed (([one], 0) : NonDivisibilityOfProductPolynomialInstance) ∧
    nonDivisibilityOfProductPolynomialDec
      (bitEncode (([one], 0) : NonDivisibilityOfProductPolynomialInstance)) = false := by
  have hw : ¬ WellFormed (([one], 0) : NonDivisibilityOfProductPolynomialInstance) := by
    unfold WellFormed; decide
  refine ⟨fun h => ?_, hw, ?_⟩
  · simp [sparsePoly] at h
  · simp [nonDivisibilityOfProductPolynomialDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : nonDivisibilityOfProductPolynomialDec [true] = false := by
  have h : bitDecode (α := NonDivisibilityOfProductPolynomialInstance) [true] = none := rfl
  simp [nonDivisibilityOfProductPolynomialDec, h]

end MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomial
