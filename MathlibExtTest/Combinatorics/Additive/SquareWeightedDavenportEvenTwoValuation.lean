/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportEvenTwoValuation
import MathlibExt.Combinatorics.Additive.SquareWeightedOddTwoValuation
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsEvenSquare
import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsNonsquareEvenTwoValuation

/-! # Sharp and strict cases of the square-weighted lower bound -/

namespace MathlibExtTest.SquareWeightedDavenportEvenTwoValuation

open MetaMathlibExt

private noncomputable abbrev D (n : ℕ) := weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n)

private theorem valuation_twelve : (12 : ℕ).factorization 2 = 2 := by
  change (2 ^ 2 * 3 : ℕ).factorization 2 = 2
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]

private theorem valuation_sixteen : (16 : ℕ).factorization 2 = 4 :=
  Nat.factorization_pow_self (n := 4) Nat.prime_two

-- At valuation two, the nonsquare 12 attains the lower bound.
example : 3 ≤ D 12 := weightedDavenport_squareSet_even_twoValuation_lowerBound 12
  (by decide) (by rw [valuation_twelve]; decide) (by rw [valuation_twelve])

example : D 12 = 3 := (squareSet_constants_nonsquare_even_twoValuation 12
  (by decide) (by norm_num) (by rw [valuation_twelve]; decide)).2.1

-- The square 16 has valuation four, and the inequality is strict.
example : 3 ≤ D 16 := weightedDavenport_squareSet_even_twoValuation_lowerBound 16
  (by decide) (by rw [valuation_sixteen]; decide) (by rw [valuation_sixteen]; decide)

example : D 16 = 4 := (squareSet_constants_evenSquare 16 (by decide) (by decide) ⟨4, rfl⟩).2.1

-- At odd valuation three the constant drops below the claimed bound.
example : D 8 = 2 := (squareSet_constants_odd_twoValuation 8 (by decide) (by decide)
  (by rw [show (8 : ℕ).factorization 2 = 3 from Nat.factorization_pow_self (n := 3) Nat.prime_two]
      decide)).2.1

end MathlibExtTest.SquareWeightedDavenportEvenTwoValuation
