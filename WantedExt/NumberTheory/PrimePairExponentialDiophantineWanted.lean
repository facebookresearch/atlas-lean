/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import MathlibExt.NumberTheory.PrimePairOneAddTwoPowMulPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowAddPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowAddTwoPowEvenMulPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowSubPowEqSq
public import MathlibExt.NumberTheory.PrimePairPowSubTwoPowOddMulPowEqSq
public import MathlibExt.NumberTheory.PrimePairTwoPowEvenMulPowSubPowEqSq
public import MathlibExt.NumberTheory.PrimePairTwoPowOddMulPowSubPowEqSq
public import MathlibExt.NumberTheory.PrimePowAddOneEqSq
public import MathlibExt.NumberTheory.ThreePowEqSqAddTwoIff
public import MathlibExt.NumberTheory.TwoAddSevenPowEqSqIff
public import MathlibExt.NumberTheory.PrimePairExponentialDiophantinePrimePairPowAddTwoPowOddMulPowNeSq
public import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoMulSqAddOneEqThreePowIff
public import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTeraiPythagoreanOfPrimeOfModEight
public import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoPowThreePowSixPowEqSqSolutions

/-!
# The equations `(-1)^α pˣ + (-1)^β (2ᵏ(2p - 1))ʸ = z²` for prime pairs `(p, 2p - 1)`

Statements from Jing Zhang and Yuan Li, *On the Equation
(-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024),
Article A64. The statement `prime_pair_pow_add_two_pow_odd_mul_pow_ne_sq` is proved in
`MathlibExt.NumberTheory.PrimePairExponentialDiophantinePrimePairPowAddTwoPowOddMulPowNeSq`.
The statement `two_mul_sq_add_one_eq_three_pow_iff` is proved in
`MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoMulSqAddOneEqThreePowIff`.
The statement `terai_pythagorean_of_prime_of_mod_eight` is proved in
`MathlibExt.NumberTheory.PrimePairExponentialDiophantineTeraiPythagoreanOfPrimeOfModEight`.
The statement `two_pow_three_pow_six_pow_eq_sq_solutions` is proved in
`MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoPowThreePowSixPowEqSqSolutions`.
All unknowns `x`, `y`, `z` are non-negative integers; equations with a subtraction are read
in `ℤ`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Integer points on three Mordell curves.** The integer solutions of $y^2 = x^3 - 2$ are
exactly $(x, y) = (3, 5)$ and $(3, -5)$, the integer solutions of $y^2 = x^3 - 18$ are exactly
$(x, y) = (3, 3)$ and $(3, -3)$, and $y^2 = x^3 - 162$ has no integer solutions.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Lemma 7 (quoted from the LMFDB). -/
theorem_wanted mordell_curves_two_eighteen_one_six_two_integer_points :
    (∀ x y : ℤ, y ^ 2 = x ^ 3 - 2 ↔ x = 3 ∧ (y = 5 ∨ y = -5)) ∧
      (∀ x y : ℤ, y ^ 2 = x ^ 3 - 18 ↔ x = 3 ∧ (y = 3 ∨ y = -3)) ∧
      ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 - 162

end

end MetaMathlibExt
