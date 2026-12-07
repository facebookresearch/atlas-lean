/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyRankTwoDivPeriod
import Mathlib.Tactic.NormNum

/-! # Tests for the numerator count below $2/k$ -/

namespace MathlibExtTest.NumberTheory.FareyNumeratorTwoDivFormula

open MathlibExt.NumberTheory.FareyNumeratorWanted

-- The denominators above 9/2 and at most 7 are 5, 6 and 7; only 5 and 7 are coprime to 3.
example : fareyNumeratorCountBelow 7 3 (2 / ((3 : ℕ) : ℚ)) = 2 := by
  rw [fareyNumeratorCountBelow_two_div_eq_card_Ioc 7 3 3 (by decide) (by decide)]
  decide

-- The independent arithmetic uses φ(3) = 2 and only the divisor 3 has a nonzero remainder.
example :
    (7 : ℚ) * Nat.totient 3 / 3 - (3 : ℚ) / 2 * Nat.totient 3 -
      ∑ d ∈ (3 : ℕ).divisors,
        (ArithmeticFunction.moebius d : ℚ) * (((7 % d : ℕ) : ℚ) / d) = 2 := by
  have hd : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hd, Finset.sum_insert (by decide), Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    Nat.totient_prime Nat.prime_three]
  norm_num

-- An even numerator has a midpoint, but that denominator is not coprime to it.
example : fareyNumeratorCountBelow 9 4 (2 / ((3 : ℕ) : ℚ)) = 2 := by
  rw [fareyNumeratorCountBelow_two_div_eq_card_Ioc 9 4 3 (by decide) (by decide)]
  decide

example : (fareyNumeratorCountBelow 7 3 (2 / ((3 : ℕ) : ℚ)) : ℚ) =
    (7 : ℚ) * Nat.totient 3 / 3 - (3 : ℚ) / 2 * Nat.totient 3 -
      ∑ d ∈ (3 : ℕ).divisors,
        (ArithmeticFunction.moebius d : ℚ) * (((7 % d : ℕ) : ℚ) / d) :=
  fareyNumeratorCountBelow_two_div_formula 3 7 3 (by decide) ⟨1, rfl⟩ (by decide) (by decide)

end MathlibExtTest.NumberTheory.FareyNumeratorTwoDivFormula
