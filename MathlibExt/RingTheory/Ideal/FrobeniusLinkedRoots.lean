/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Elements linked by a Frobenius congruence

`Ideal.frobenius_linked_eq_or_eq`: let `R` be a commutative ring, `σ` an `R`-algebra automorphism
of a commutative `R`-algebra `A` and `𝔮` a prime ideal of `A` with `σ a ≡ a ^ p (mod 𝔮)` for every
`a`. Let `S ⊆ A` be stable under `σ`, with its elements pairwise distinct modulo `𝔮`. If `x, y ∈ S`
satisfy `(x ^ p - y) (x - y ^ p) ∈ 𝔮`, then `σ x = y` or `σ y = x`, and so
`minpoly R x = minpoly R y`, where `minpoly` is zero on elements not integral over `R`.

As `𝔮` is prime, `x ^ p - y ∈ 𝔮` or `x - y ^ p ∈ 𝔮`. In the first case `σ x ≡ x ^ p ≡ y`, and
`σ x ∈ S`, so `σ x = y`; the second case is the same with `x` and `y` exchanged.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 21, §21.1,
  equation (1), p. 2 (the Frobenius congruence `σ_𝔭(x) ≡ x ^ N𝔭 mod 𝔮`), and the proof of
  Theorem 21.1, condition (iv) and the last paragraph, pp. 3–4, where distinctness modulo `𝔮`
  turns a congruence between `j`-invariants into an equality.
-/

@[expose] public section

namespace Ideal

/-- **Frobenius-linked elements.** Let `R` be a commutative ring, `A` a commutative `R`-algebra,
`𝔮` a prime ideal of `A`, `p` a natural number and `σ` an `R`-algebra automorphism of `A` with
`σ a - a ^ p ∈ 𝔮` for every `a ∈ A`. Let `S ⊆ A` be a set with `σ(S) ⊆ S` whose elements are
pairwise distinct modulo `𝔮`. If `x, y ∈ S` satisfy `(x ^ p - y) * (x - y ^ p) ∈ 𝔮`, then
`σ x = y` or `σ y = x`, and `minpoly R x = minpoly R y`, where `minpoly` is zero on elements not
integral over `R`. -/
theorem frobenius_linked_eq_or_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : Ideal A) [q.IsPrime] {p : ℕ} (σ : A ≃ₐ[R] A) (hσ : ∀ a : A, σ a - a ^ p ∈ q)
    (S : Set A) (hσS : ∀ s ∈ S, σ s ∈ S) (hS : S.InjOn (Ideal.Quotient.mk q)) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : (x ^ p - y) * (x - y ^ p) ∈ q) :
    (σ x = y ∨ σ y = x) ∧ minpoly R x = minpoly R y := by
  have key : σ x = y ∨ σ y = x := by
    rcases Ideal.IsPrime.mem_or_mem ‹_› hxy with h | h
    · left
      refine hS (hσS x hx) hy ?_
      rw [Ideal.Quotient.eq]
      have := Ideal.add_mem q (hσ x) h
      rwa [sub_add_sub_cancel] at this
    · right
      refine hS (hσS y hy) hx ?_
      rw [Ideal.Quotient.eq]
      have := Ideal.sub_mem q (hσ y) h
      rwa [sub_sub_sub_cancel_right] at this
  refine ⟨key, ?_⟩
  rcases key with h | h
  · rw [← h, minpoly.algEquiv_eq]
  · rw [← h, minpoly.algEquiv_eq]

end Ideal
