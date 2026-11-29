/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.FrobeniusLinkedRoots

#check @Ideal.frobenius_linked_eq_or_eq

/-- An element linked to itself (`x = y`): the first clause shows that any `x ∈ S` with
`(x ^ p - x) (x - x ^ p) ∈ 𝔮` is fixed by `σ`. -/
example {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (q : Ideal A) [q.IsPrime] {p : ℕ}
    (σ : A ≃ₐ[R] A) (hσ : ∀ a : A, σ a - a ^ p ∈ q) (S : Set A) (hσS : ∀ s ∈ S, σ s ∈ S)
    (hS : S.InjOn (Ideal.Quotient.mk q)) {x : A} (hx : x ∈ S)
    (hxx : (x ^ p - x) * (x - x ^ p) ∈ q) : σ x = x := by
  have h := (Ideal.frobenius_linked_eq_or_eq q σ hσ S hσS hS hx hx hxx).1
  exact h.elim id id
