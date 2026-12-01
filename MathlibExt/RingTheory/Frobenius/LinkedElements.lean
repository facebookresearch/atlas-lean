/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Elements linked by a Frobenius congruence

Let `𝔮` be a prime ideal of a commutative ring `A` and `σ : A → A` a map with
`σ a ≡ a ^ p (mod 𝔮)` for every `a`. Let `S ⊆ A` be mapped into itself by `σ`, with its elements
pairwise distinct modulo `𝔮`.

* `Ideal.frobenius_linked_eq_or_eq`: if `x, y ∈ S` satisfy `(x ^ p - y) (x - y ^ p) ∈ 𝔮`, then
  `σ x = y` or `σ y = x`.
* `Ideal.isConjRoot_of_frobenius_linked`: when `σ` is an `R`-algebra automorphism of an
  `R`-algebra `A`, such `x` and `y` are conjugate over `R` (`IsConjRoot R x y`, that is,
  `minpoly R x = minpoly R y`, where `minpoly` is zero on elements not integral over `R`).

As `𝔮` is prime, `x ^ p - y ∈ 𝔮` or `x - y ^ p ∈ 𝔮`. In the first case `σ x ≡ x ^ p ≡ y`, and
`σ x ∈ S`, so `σ x = y`; the second case is the same with `x` and `y` exchanged. The conjugacy is
then `isConjRoot_of_algEquiv`.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 21, §21.1,
  equation (1), p. 2 (the Frobenius congruence `σ_𝔭(x) ≡ x ^ N𝔭 mod 𝔮`), and the proof of
  Theorem 21.1, condition (iv) and the last paragraph, pp. 3–4, where distinctness modulo `𝔮`
  turns a congruence between `j`-invariants into an equality.
-/

@[expose] public section

namespace Ideal

variable {A : Type*} [CommRing A] {q : Ideal A} [q.IsPrime] {p : ℕ} {σ : A → A} {S : Set A}

/-- **Frobenius-linked elements.** Let `𝔮` be a prime ideal of a commutative ring `A`, `p` a
natural number and `σ : A → A` a map with `σ a - a ^ p ∈ 𝔮` for every `a ∈ A`. Let `S ⊆ A` be a
set mapped into itself by `σ` whose elements are pairwise distinct modulo `𝔮`. If `x, y ∈ S`
satisfy `(x ^ p - y) * (x - y ^ p) ∈ 𝔮`, then `σ x = y` or `σ y = x`. -/
theorem frobenius_linked_eq_or_eq (hσ : ∀ a : A, σ a - a ^ p ∈ q) (hσS : Set.MapsTo σ S S)
    (hS : S.InjOn (Ideal.Quotient.mk q)) {x y : A} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : (x ^ p - y) * (x - y ^ p) ∈ q) : σ x = y ∨ σ y = x := by
  rcases Ideal.IsPrime.mem_or_mem ‹_› hxy with h | h
  · left
    refine hS (hσS hx) hy ?_
    rw [Ideal.Quotient.eq]
    have := Ideal.add_mem q (hσ x) h
    rwa [sub_add_sub_cancel] at this
  · right
    refine hS (hσS hy) hx ?_
    rw [Ideal.Quotient.eq]
    have := Ideal.sub_mem q (hσ y) h
    rwa [sub_sub_sub_cancel_right] at this

/-- **Frobenius-linked elements are conjugate.** Let `R` be a commutative ring, `A` a
commutative `R`-algebra, `𝔮` a prime ideal of `A`, `p` a natural number and `σ` an `R`-algebra
automorphism of `A` with `σ a - a ^ p ∈ 𝔮` for every `a ∈ A`. Let `S ⊆ A` be a set mapped into
itself by `σ` whose elements are pairwise distinct modulo `𝔮`. If `x, y ∈ S` satisfy
`(x ^ p - y) * (x - y ^ p) ∈ 𝔮`, then `x` and `y` are conjugate over `R`: `IsConjRoot R x y`,
that is, `minpoly R x = minpoly R y`, where `minpoly` is zero on elements not integral over
`R`. -/
theorem isConjRoot_of_frobenius_linked {R : Type*} [CommRing R] [Algebra R A] {τ : A ≃ₐ[R] A}
    (hτ : ∀ a : A, τ a - a ^ p ∈ q) (hτS : Set.MapsTo τ S S) (hS : S.InjOn (Ideal.Quotient.mk q))
    {x y : A} (hx : x ∈ S) (hy : y ∈ S) (hxy : (x ^ p - y) * (x - y ^ p) ∈ q) :
    IsConjRoot R x y := by
  rcases frobenius_linked_eq_or_eq hτ hτS hS hx hy hxy with h | h
  · rw [← h]
    exact isConjRoot_of_algEquiv x τ
  · rw [← h]
    exact (isConjRoot_of_algEquiv y τ).symm

end Ideal
