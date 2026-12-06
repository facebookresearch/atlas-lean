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
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Polynomial Fermat congruence characterizes primes

The unreduced polynomial identity used in the AKS primality test is an
identity over `ZMod n`, not in a quotient by a polynomial. The variable is
unrestricted, so the congruence compares every coefficient.
-/

namespace Nat

/-- **Polynomial Fermat congruence characterizes primes.** For `n ≥ 2` and an integer `a`
coprime to `n`, the number `n` is prime if and only if `(X + a)^n ≡ X^n + a (mod n)`.
The equality in `Polynomial (ZMod n)` expresses congruence of every coefficient over the
integers, with no reduction by a polynomial in `X`.

Source: M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*, Ann. of Math. 160 (2004),
781–793, [Lemma 2.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p12.pdf).
-/
public theorem_wanted prime_iff_polynomial_fermat_congruence (n : ℕ) (a : ℤ)
    (hn : 2 ≤ n) (ha : Int.gcd a (n : ℤ) = 1) :
    n.Prime ↔
      ((Polynomial.X : Polynomial (ZMod n)) + Polynomial.C (a : ZMod n)) ^ n =
        Polynomial.X ^ n + Polynomial.C (a : ZMod n)

end Nat
