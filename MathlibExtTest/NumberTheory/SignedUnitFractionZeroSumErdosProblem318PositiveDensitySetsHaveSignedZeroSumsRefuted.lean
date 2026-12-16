/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignedUnitFractionZeroSumErdosProblem318PositiveDensitySetsHaveSignedZeroSumsRefuted
import Mathlib.Tactic.NormNum

/-!
# Tests of the refutation of Erdős Problem 318, second question

The statement is proved under its name. For the natural numbers themselves, property `P₁` is
witnessed in a small case: with `f(1) = -1` and `f = 1` elsewhere, `1/2 + 1/3 + 1/6 = 1` gives
the vanishing sum over `{1, 2, 3, 6}`.

Source: T. F. Bloom, Erdős Problems, Problem #318, https://www.erdosproblems.com/318.
-/

namespace MathlibExtTest.NumberTheory
namespace
  SignedUnitFractionZeroSumErdosProblem318PositiveDensitySetsHaveSignedZeroSumsRefuted

open MathlibExt.NumberTheory.SignedUnitFractionZeroSumErdosProblem318Wanted

/-- The statement is proved and available under its name. -/
example : ¬ positiveDensitySetsHaveSignedZeroSums :=
  positiveDensitySetsHaveSignedZeroSums_refuted

/-- A vanishing signed unit fraction sum: `-1/1 + 1/2 + 1/3 + 1/6 = 0`. -/
example : ∑ n ∈ ({1, 2, 3, 6} : Finset ℕ), ((if n = 1 then -1 else 1 : ℤ) : ℚ) / n = 0 := by
  decide +kernel

end SignedUnitFractionZeroSumErdosProblem318PositiveDensitySetsHaveSignedZeroSumsRefuted
end MathlibExtTest.NumberTheory
