/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.DedekindDomain.PolynomialCongruenceRigidity

open Polynomial

/-- Over `ℤ`, the polynomials `X` and `X + 2` are congruent only modulo finitely many primes. -/
example : {𝔭 : Ideal ℤ | 𝔭.IsPrime ∧
    (X : ℤ[X]).map (Ideal.Quotient.mk 𝔭) = (X + 2 : ℤ[X]).map (Ideal.Quotient.mk 𝔭)}.Finite :=
  Polynomial.finite_setOf_isPrime_map_eq (by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this)
