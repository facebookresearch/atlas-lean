/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DedekindDomain.FiniteSupport
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Congruences of polynomials modulo infinitely many primes

Over a Dedekind domain, two distinct polynomials are congruent modulo only finitely many primes
(`Polynomial.finite_setOf_isPrime_map_eq`). Hence a polynomial congruent, modulo each prime of an
infinite set, to some element of a finite set `Y` lies in `Y`
(`Polynomial.mem_of_forall_mem_primes_exists_congr`), and distinct elements of `Y` stay distinct
modulo all but finitely many primes (`Polynomial.finite_setOf_isPrime_not_injOn_map`):
Deligne–Serre §8.5 and the finiteness of `L ∖ L'` in §8.6.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

-- Two distinct polynomials over a Dedekind domain are congruent modulo only finitely many primes.
theorem finite_setOf_isPrime_map_eq {P Q : R[X]} (hPQ : P ≠ Q) :
    {𝔭 : Ideal R | 𝔭.IsPrime ∧
      P.map (Ideal.Quotient.mk 𝔭) = Q.map (Ideal.Quotient.mk 𝔭)}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n, P.coeff n ≠ Q.coeff n := by
    by_contra h
    push Not at h
    exact hPQ (by ext m; exact h m)
  refine (Ideal.finite_setOf_isPrime_and_mem (sub_ne_zero.mpr hn)).subset ?_
  rintro 𝔭 ⟨h𝔭, heq⟩
  refine ⟨h𝔭, ?_⟩
  have := congrArg (fun F => F.coeff n) heq
  simp only [coeff_map] at this
  exact Ideal.Quotient.eq.mp this

-- A polynomial congruent, modulo each prime of an infinite set, to some element of a finite set
-- `Y` lies in `Y`.
theorem mem_of_forall_mem_primes_exists_congr {Y : Finset R[X]} {P : R[X]} {S : Set (Ideal R)}
    (hS : S.Infinite) (hprime : ∀ 𝔭 ∈ S, 𝔭.IsPrime)
    (h : ∀ 𝔭 ∈ S, ∃ Q ∈ Y, P.map (Ideal.Quotient.mk 𝔭) = Q.map (Ideal.Quotient.mk 𝔭)) :
    P ∈ Y := by
  by_contra hP
  apply hS
  refine (Set.Finite.biUnion Y.finite_toSet fun Q _ =>
    finite_setOf_isPrime_map_eq (P := P) (Q := Q) ?_).subset ?_
  · rintro rfl
    exact hP ‹_›
  · intro 𝔭 h𝔭
    obtain ⟨Q, hQ, heq⟩ := h 𝔭 h𝔭
    exact Set.mem_biUnion hQ ⟨hprime 𝔭 h𝔭, heq⟩

-- Distinct elements of a finite set of polynomials stay distinct modulo all but finitely many
-- primes.
theorem finite_setOf_isPrime_not_injOn_map (Y : Finset R[X]) :
    {𝔭 : Ideal R | 𝔭.IsPrime ∧
      ¬Set.InjOn (Polynomial.map (Ideal.Quotient.mk 𝔭)) (Y : Set R[X])}.Finite := by
  classical
  refine (Set.Finite.biUnion Y.finite_toSet fun Q _ =>
    Set.Finite.biUnion (Y.filter (· ≠ Q)).finite_toSet fun Q' hQ' =>
      finite_setOf_isPrime_map_eq (P := Q) (Q := Q') ?_).subset ?_
  · exact fun h => (Finset.mem_filter.mp hQ').2 h.symm
  · rintro 𝔭 ⟨h𝔭, hinj⟩
    simp only [Set.InjOn, not_forall] at hinj
    obtain ⟨Q, hQ, Q', hQ', heq, hne⟩ := hinj
    refine Set.mem_biUnion hQ (Set.mem_biUnion ?_ ⟨h𝔭, heq⟩)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hQ', fun h => hne h.symm⟩

/-- **Congruences modulo infinitely many primes between polynomials over a Dedekind domain.** Let
`R` be a Dedekind domain (for instance the ring of integers of a number field) and `Y` a finite set
of polynomials over `R`. Then

1. distinct elements of `Y` remain distinct modulo all but finitely many prime ideals `𝔭` of `R`;
2. if a polynomial `P` over `R` is congruent modulo `𝔭`, coefficientwise, to some element of `Y`
   for every `𝔭` in an infinite set of prime ideals, then `P ∈ Y`.

Both rest on the fact that a nonzero element of `R` lies in only finitely many prime ideals: a
nonzero coefficient of `R - S`, for `R ≠ S`, or of `P - Q`, for `P ≠ Q ∈ Y`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.5, pp. 525–526 ("Comme Y est fini, il existe un R tel que la congruence
ci-dessus soit satisfaite pour une infinité de l, et l'on a donc l'égalité"), and §8.6, p. 526
("l'ensemble L - L' est fini"). -/
theorem congr_mod_primes_properties (Y : Finset R[X]) :
    {𝔭 : Ideal R | 𝔭.IsPrime ∧
        ¬Set.InjOn (Polynomial.map (Ideal.Quotient.mk 𝔭)) (Y : Set R[X])}.Finite ∧
      ∀ (P : R[X]) (S : Set (Ideal R)), S.Infinite → (∀ 𝔭 ∈ S, 𝔭.IsPrime) →
        (∀ 𝔭 ∈ S, ∃ Q ∈ Y, P.map (Ideal.Quotient.mk 𝔭) = Q.map (Ideal.Quotient.mk 𝔭)) →
          P ∈ Y :=
  ⟨finite_setOf_isPrime_not_injOn_map Y, fun _ _ hS hprime h =>
    mem_of_forall_mem_primes_exists_congr hS hprime h⟩

end Polynomial
