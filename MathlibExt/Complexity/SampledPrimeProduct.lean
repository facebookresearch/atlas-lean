/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Fibers of multiplication after sampling two primes

The inputs are two seeds, not two canonical primes. A sampler may return the same prime on
many different seeds. An inverse of the product need only give *some* two seeds, but applying
the sampler to those seeds still returns the original unordered pair of prime factors.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint author draft,
8 January 2007, Example 10.2, printed p. 189, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This verifies the sampled-product construction and the information in an inverse image; it does
not assume or establish any conjecture on average-case hardness.
-/

public section

namespace ComplexityTheory.SampledPrimeProduct

open Finset

/-- **Multiply two outputs of a prime sampler.**
On an ordered pair of seeds, apply the same map to each seed and multiply the resulting natural
numbers. The sampler need not be uniform or injective. The prime-output assumption is imposed
in the fiber and verification theorems, not in the evaluation of the map.

Source: Arora and Barak, 8 January 2007 draft, Example 10.2, p. 189,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the second product map in the
example, where random tapes rather than prime values are the inputs. -/
@[expose] def product {S : Type*} (A : S → ℕ) (s : S × S) : ℕ := A s.1 * A s.2

private theorem prime_pairs {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hu : u.Prime)
    : u * v = p * q ↔ (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  constructor
  · intro h
    have hd : u ∣ p * q := h ▸ dvd_mul_right u v
    rcases hu.dvd_mul.mp hd with hl | hr
    · have h' := ((Nat.dvd_prime hp).mp hl).resolve_left hu.ne_one
      subst u; exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩
    · have h' := ((Nat.dvd_prime hq).mp hr).resolve_left hu.ne_one
      subst u; rw [mul_comm p q] at h
      exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hq.pos h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [mul_comm]

/-- **Width-bounded inversion cannot use a trivial factorization of an oversized semiprime.**
For primes $p,q<2^n$ with $pq\ge 2^n$, the only pairs of $n$-bit integers whose product is $pq$
are $(p,q)$ and $(q,p)$, possibly identical. The recovered factors are not assumed prime. The
size condition matters: without it, the pair $(1,pq)$ would be a legal inverse.

Source: Arora and Barak, 8 January 2007 draft, Example 10.2, p. 189,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the first, fixed-width product
construction on prime inputs. The size condition makes the reference to balanced factors precise;
no lower bound on the cost of inverting multiplication is asserted. -/
theorem bounded_factors {n : ℕ} (p q u v : Fin (2 ^ n)) (hp : p.val.Prime) (hq : q.val.Prime)
    (large : 2 ^ n ≤ p.val * q.val) :
    u.val * v.val = p.val * q.val ↔ (u = p ∧ v = q) ∨ (u = q ∧ v = p) := by
  constructor
  · intro h
    have uv : u.val ≠ 1 := by
      intro he; rw [he, one_mul] at h; have := v.isLt; omega
    have vv : v.val ≠ 1 := by
      intro he; rw [he, mul_one] at h; have := u.isLt; omega
    have hd : p.val ∣ u.val * v.val := h.symm ▸ dvd_mul_right _ _
    rcases hp.dvd_mul.mp hd with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ha, mul_assoc] at h
      have he := Nat.eq_of_mul_eq_mul_left hp.pos h
      have hdiv : v.val ∣ q.val := he ▸ dvd_mul_left _ _
      have hv := ((Nat.dvd_prime hq).mp hdiv).resolve_left vv
      have hone : a = 1 := Nat.eq_of_mul_eq_mul_right hq.pos (by simpa [hv] using he)
      exact Or.inl ⟨Fin.ext (by simpa [hone] using ha), Fin.ext hv⟩
    · rw [mul_comm u.val v.val, ha, mul_assoc] at h
      have he := Nat.eq_of_mul_eq_mul_left hp.pos h
      have hdiv : u.val ∣ q.val := he ▸ dvd_mul_left _ _
      have hu := ((Nat.dvd_prime hq).mp hdiv).resolve_left uv
      have hone : a = 1 := Nat.eq_of_mul_eq_mul_right hq.pos (by simpa [hu] using he)
      exact Or.inr ⟨Fin.ext hu, Fin.ext (by simpa [hone] using ha)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [mul_comm]

/-- **All inverse seeds recover the same unordered prime factors.**
For a prime-valued sampler and primes $p,q$, the pairs of seeds mapping to $pq$ are exactly the
product of the two individual seed fibers together with its transpose. This holds when a prime
has no seeds and when $p = q$; in the square case the two products are identical.

Source: Arora and Barak, 8 January 2007 draft, Example 10.2, p. 189,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Unique factorization is the source's reason
that any inverse recovers the factors; the union records possible seed multiplicities. -/
theorem fiber {S : Type*} [Fintype S] [DecidableEq S] (A : S → ℕ) (hA : ∀ s, (A s).Prime)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    let P := univ.filter (fun s ↦ A s = p)
    let Q := univ.filter (fun s ↦ A s = q)
    (univ.filter (fun z : S × S ↦ product A z = p * q)) = (P ×ˢ Q) ∪ (Q ×ˢ P) := by
  intro P Q; apply Finset.ext; intro z
  simp only [P, Q, mem_filter, mem_univ, true_and, mem_union, mem_product, product]
  apply Iff.trans ?_ (prime_pairs hp hq (hA z.1))
  exact ⟨fun hz ↦ (mem_filter.mp hz).2, fun hz ↦ mem_filter.mpr ⟨mem_univ _, hz⟩⟩

/-- **Exact seed multiplicity of a semiprime.**
If $p,q$ have $c_p,c_q$ seeds, then $pq$ has $2c_pc_q$ ordered inverse seeds when $p\ne q$ and
$c_p^2$ when $p = q$. Thus uniform independent seeds need not induce a uniform law on products.
The count includes the case when a requested prime is outside the sampler's image.

Source: Arora and Barak, 8 January 2007 draft, Example 10.2, p. 189,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This computes the precise count for the
source's product sampler; the source itself states the unordered-factor conclusion. -/
theorem fiber_card {S : Type*} [Fintype S] (A : S → ℕ) (hA : ∀ s, (A s).Prime)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    let a := (univ.filter (fun s ↦ A s = p)).card
    let b := (univ.filter (fun s ↦ A s = q)).card
    (univ.filter (fun z ↦ product A z = p * q)).card = if p = q then a ^ 2 else 2 * a * b := by
  classical
  intro a b; rw [fiber A hA hp hq]
  by_cases he : p = q
  · subst q; simp [a, card_product, pow_two]
  · rw [ite_eq_right he, card_union_of_disjoint]
    · simp [a, b, card_product]; ring
    · apply Finset.disjoint_left.mpr; intro z hz hz'
      exact he ((mem_filter.mp (mem_product.mp hz).1).2.symm.trans
        (mem_filter.mp (mem_product.mp hz').1).2)

/-- **Read and verify a prime-factor certificate from a proposed inverse.**
On target $y$, run the candidate inverse once. Reject an absent reply or a pair whose sampled
product is not $y$; otherwise return both sampled values in nondecreasing order. If the sampler
has prime outputs this is a checked prime factorization, including a squared prime.

Source: Arora and Barak, 8 January 2007 draft, Example 10.2, p. 189,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source reads the factors by evaluating
the sampler on an inverse pair; verification, sorting and the missing reply are explicit here. -/
@[expose] def certificate {S : Type*} (A : S → ℕ) (candidate : ℕ → Option (S × S)) (y : ℕ) :
    Option (ℕ × ℕ) := (candidate y).bind fun z ↦ if product A z = y then
      some (min (A z.1) (A z.2), max (A z.1) (A z.2)) else none

/-- **Pointwise equivalence of successful inversion and correct factor recovery.**
For every seed pair $s$ and a prime-valued sampler, the checked certificate at its product is
the sorted pair of the original primes exactly when the candidate supplies a preimage. The
candidate need not recover the original seeds or their order. The equality of success events
therefore holds under any input distribution, without a randomness or running-time hypothesis.

Source: Arora and Barak, 8 January 2007 draft, Example 10.2, p. 189,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This formalizes why any successful
inverse yields the factors; the conjectured one-wayness of the function is not asserted. -/
theorem certificate_iff {S : Type*} (A : S → ℕ) (hA : ∀ z, (A z).Prime)
    (candidate : ℕ → Option (S × S)) (s : S × S) :
    certificate A candidate (product A s) = some (min (A s.1) (A s.2), max (A s.1) (A s.2)) ↔
    ∃ z, candidate (product A s) = some z ∧ product A z = product A s := by
  cases h : candidate (product A s) with
  | none => simp [certificate, h]
  | some z =>
    by_cases he : product A z = product A s
    · rcases (prime_pairs (hA s.1) (hA s.2) (hA z.1)).mp he with hh | hh
      · simp [certificate, h, he, hh.1, hh.2]
      · simp [certificate, h, he, hh.1, hh.2, min_comm, max_comm]
    · simp [certificate, h, he]

end ComplexityTheory.SampledPrimeProduct
