/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SexticFirstTranspositionPrime

#print axioms Polynomial.sextic_first_transposition_factorization_prime

open Polynomial

/-- The set of primes in the exported statement. -/
abbrev sexticTranspositionPrimes : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ a b c d : ZMod p, [a, b, c, d].Nodup ∧ ∃ q : (ZMod p)[X],
    Irreducible q ∧ q.natDegree = 2 ∧
    (X ^ 6 + X ^ 4 + X + 3 : (ZMod p)[X]) = (X - C a) * (X - C b) * (X - C c) * (X - C d) * q}

example : 311 ∈ sexticTranspositionPrimes := sextic_first_transposition_factorization_prime.1

example : 307 ∉ sexticTranspositionPrimes := fun h => by
  have := sextic_first_transposition_factorization_prime.2 h
  omega

/-- The roots mod `311` are `67`, `108`, `193` and `304`. -/
example : ∀ x : ZMod 311,
    x ^ 6 + x ^ 4 + x + 3 = 0 ↔ x ∈ ({67, 108, 193, 304} : Finset (ZMod 311)) := by
  decide +kernel

/-- The only root mod `307` is `242`. -/
example : ∀ x : ZMod 307, x ^ 6 + x ^ 4 + x + 3 = 0 ↔ x = 242 := by
  decide +kernel
