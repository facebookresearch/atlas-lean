/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.GCD
public import WantedExt.Complexity.KeyTheorems.PrimesInPWanted

namespace MetaMathlibExt.Complexity.KeyTheorems.PrimesInP

/-- **Polynomial Fermat congruence characterizes primes.** For a natural number `n ≥ 2`
and an integer `a` coprime to `n`, `n` is prime if and only if every coefficient of
`(X + a)^n - X^n - a` in `ℤ[X]` is divisible by `n`.

Sources: M. Agrawal, N. Kayal, and N. Saxena, "PRIMES is in P", Annals of Mathematics
160(2) (2004), 781–793; G. H. Hardy and E. M. Wright, *An Introduction to the Theory
of Numbers*, 6th ed., Oxford University Press, 2008. -/
public theorem_wanted prime_iff_polynomial_fermat_congruence (n : ℕ) (a : ℤ)
    (hn : 2 ≤ n) (ha : Int.gcd a (n : ℤ) = 1) :
    Nat.Prime n ↔ ∀ i : ℕ,
      (n : ℤ) ∣ (((Polynomial.X + Polynomial.C a) ^ n - Polynomial.X ^ n -
        Polynomial.C a : Polynomial ℤ).coeff i)

end MetaMathlibExt.Complexity.KeyTheorems.PrimesInP
