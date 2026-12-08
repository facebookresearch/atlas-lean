/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Frobenius.LinkedElements

#check @Ideal.frobenius_linked_eq_or_eq
#check @Ideal.isConjRoot_of_frobenius_linked

/-- The dichotomy needs only a map `σ : A → A`, not an automorphism: with the hypotheses as
variables, an element of `S` linked to itself (`x = y`) is fixed by `σ`. -/
example {A : Type*} [CommRing A] {q : Ideal A} [q.IsPrime] {p : ℕ} {σ : A → A} {S : Set A}
    (hσ : ∀ a : A, σ a - a ^ p ∈ q) (hσS : Set.MapsTo σ S S)
    (hS : S.InjOn (Ideal.Quotient.mk q)) {x : A} (hx : x ∈ S)
    (hxx : (x ^ p - x) * (x - x ^ p) ∈ q) : σ x = x :=
  (Ideal.frobenius_linked_eq_or_eq hσ hσS hS hx hx hxx).elim id id
