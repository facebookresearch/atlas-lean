/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Jacobson.LargeField

/-!
# Tests for the Nullstellensatz for algebras with fewer generators than the base field
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Jacobson.LargeField

open Cardinal

/-- A polynomial ring in countably many variables over an uncountable field is Jacobson. -/
example {k : Type} [Field k] (hk : ℵ₀ < #k) : IsJacobsonRing (MvPolynomial ℕ k) := by
  refine (Algebra.isAlgebraic_quotient_and_isJacobsonRing_of_lift_mk_lt (k := k)
    (MvPolynomial.X : ℕ → MvPolynomial ℕ k) (MvPolynomial.adjoin_range_X) ?_).2
  simpa using hk

/-- The residue fields at maximal ideals of a polynomial ring in countably many variables over an
uncountable field `k` are algebraic over `k`. -/
example {k : Type} [Field k] (hk : ℵ₀ < #k) (m : Ideal (MvPolynomial ℕ k)) (hm : m.IsMaximal) :
    Algebra.IsAlgebraic k (MvPolynomial ℕ k ⧸ m) :=
  (Algebra.isAlgebraic_quotient_and_isJacobsonRing_of_lift_mk_lt (k := k)
    (MvPolynomial.X : ℕ → MvPolynomial ℕ k) MvPolynomial.adjoin_range_X (by simpa using hk)).1 m hm

end MathlibExtTest.RingTheory.Jacobson.LargeField
