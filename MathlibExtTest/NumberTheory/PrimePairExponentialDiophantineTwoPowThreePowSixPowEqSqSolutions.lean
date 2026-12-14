/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoPowThreePowSixPowEqSqSolutions

/-!
# Tests for the exponential equations `±2ˣ ± (2ᵏ · 3)ʸ = z²`

The theorem identifies the square root in `2^6 + 6^2 = 10^2` and rules out
`2^7 - 6^2 = z^2` and `-2^3 + 6^3 = z^2`.
-/

namespace MathlibExtTest.NumberTheory.TwoPowThreePowSixPowEqSqSolutions

open MetaMathlibExt

#print axioms two_pow_three_pow_six_pow_eq_sq_solutions

example (z : ℕ) : (2 : ℤ) ^ 6 + 6 ^ 2 = (z : ℤ) ^ 2 ↔ z = 10 := by
  rw [two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.1]
  simp

example (z : ℕ) : (2 : ℤ) ^ 7 - 6 ^ 2 ≠ (z : ℤ) ^ 2 := by
  rw [Ne, two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.1]
  simp

example (z : ℕ) : -(2 : ℤ) ^ 3 + 6 ^ 3 ≠ (z : ℤ) ^ 2 := by
  rw [Ne, two_pow_three_pow_six_pow_eq_sq_solutions.2.2.2.2.2]
  simp

end MathlibExtTest.NumberTheory.TwoPowThreePowSixPowEqSqSolutions
