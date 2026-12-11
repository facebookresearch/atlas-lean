/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometricSumsTwoSquaresCyclotomicGeneral

open Polynomial
open MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

-- The smallest admissible index has the concrete witnesses X and 1.
example : Polynomial.cyclotomic 4 ℤ = (X : ℤ[X]) ^ 2 + 1 ^ 2 := by
  simpa using (Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two)

example : ∃ A B : ℤ[X], Polynomial.cyclotomic 4 ℤ = A ^ 2 + B ^ 2 := by
  simpa using exists_sq_add_sq_eq_cyclotomic 1 (by decide)

-- These indices require the even reduction and an odd composite case respectively.
example : ∃ A B : ℤ[X], Polynomial.cyclotomic 24 ℤ = A ^ 2 + B ^ 2 := by
  simpa using exists_sq_add_sq_eq_cyclotomic 6 (by decide)

example : ∃ A B : ℤ[X], Polynomial.cyclotomic 60 ℤ = A ^ 2 + B ^ 2 := by
  simpa using exists_sq_add_sq_eq_cyclotomic 15 (by decide)

#print axioms exists_sq_add_sq_eq_cyclotomic
