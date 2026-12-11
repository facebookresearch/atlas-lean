/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Cslib.Computability.Languages.MyhillNerode
import Mathlib.Data.Nat.PrimeFin

/-!
# Divisibility and coprimality of binary block lengths

For distinct primes $p$ and $q$, the suffix $1^p$ distinguishes the prefixes $0^p$ and $0^q$
in both languages. The divisibility test accepts the first extension only; the coprimality test
accepts the second only. Thus each language has infinitely many Nerode classes.
-/

@[expose] public section

namespace Cslib.Language

/-- **Integral-quotient block language.** It consists of the words $0^m1^n$ with $m,n\in\mathbb N$,
$n>0$ and $n\mid m$. Our convention excludes every zero denominator, including $0/0$; a zero
numerator is allowed, since every positive $n$ divides $0$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (collection dated December 28, 2018),
Lecture 3, “Finite-State Machines”, Exercise 3(k), printed p. 22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the integral-quotient criterion;
the denominator is taken to be positive here. -/
def divisibleBlocks : Language Bool :=
  {w | ∃ m n, w = List.replicate m false ++ List.replicate n true ∧ 0 < n ∧ n ∣ m}

/-- **Coprime block language.** It consists of the words $0^m1^n$ with $m,n\in\mathbb N$ and
$\gcd(m,n)=1$. Either length may vanish: then the other must be $1$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (collection dated December 28, 2018),
Lecture 3, “Finite-State Machines”, Exercise 3(l), printed p. 22 (PDF p. 57),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def coprimeBlocks : Language Bool :=
  {w | ∃ m n, w = List.replicate m false ++ List.replicate n true ∧ m.Coprime n}

-- Counting the two letters recovers both witnesses, even when one of the blocks is empty.
private theorem block_spec {P : ℕ → ℕ → Prop} {m n : ℕ} :
    (∃ i j, List.replicate m false ++ List.replicate n true =
      List.replicate i false ++ List.replicate j true ∧ P i j) ↔ P m n := by
  constructor
  · rintro ⟨i, j, h, hij⟩
    have hm : m = i := by simpa [List.count_replicate] using congrArg (List.count false) h
    have hn : n = j := by simpa [List.count_replicate] using congrArg (List.count true) h
    rwa [hm, hn]
  · exact fun h ↦ ⟨m, n, rfl, h⟩

/-- **Membership in the integral-quotient language.** For natural $m,n$, the word $0^m1^n$ passes
the integral-quotient test exactly when $n>0$ and $n\mid m$. The positive-denominator condition is
our convention.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 3, Exercise 3(k), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
nonregularity of the integral-quotient language. This membership lemma is proved here with
positive denominator and zero numerator permitted. -/
@[simp] theorem mem_divisibleBlocks {m n : ℕ} :
    List.replicate m false ++ List.replicate n true ∈ divisibleBlocks ↔ 0 < n ∧ n ∣ m :=
  block_spec (P := fun i j ↦ 0 < j ∧ j ∣ i)

/-- **Membership in the coprime block language.** For natural $m,n$, the word $0^m1^n$ belongs to
the coprime block language exactly when $\gcd(m,n)=1$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 3, Exercise 3(l), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
nonregularity of the relatively-prime block language. This membership lemma includes zero lengths
using the natural-number gcd. -/
@[simp] theorem mem_coprimeBlocks {m n : ℕ} :
    List.replicate m false ++ List.replicate n true ∈ coprimeBlocks ↔ m.Coprime n :=
  block_spec (P := Nat.Coprime)

-- In a finite Nerode quotient two prime-length zero prefixes fall in the same class.
-- In particular, they must agree after appending as many ones as the first prime.
private theorem prime_prefix_collision {L : Language Bool} (h : L.IsRegular) :
    ∃ p q : Nat.Primes, p ≠ q ∧
      (List.replicate p false ++ List.replicate p true ∈ L ↔
       List.replicate q false ++ List.replicate p true ∈ L) := by
  have := h.finite_nerodeQuotient
  obtain ⟨p, q, hpq, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun p : Nat.Primes ↦ (Quotient.mk _ (List.replicate p false) : L.NerodeQuotient))
  exact ⟨p, q, hpq, Quotient.exact heq (List.replicate p true)⟩

/-- **The integral-quotient block language is not regular.** No finite automaton recognizes
exactly the binary words $0^m1^n$ with $m,n\in\mathbb N$, $n>0$ and $n\mid m$. Excluding zero
denominators is our convention.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 3, Exercise 3(k), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks to
prove nonregularity for integral quotients of the block lengths. The proof here excludes
denominators of zero. -/
theorem not_isRegular_divisibleBlocks : ¬divisibleBlocks.IsRegular := by
  intro h
  obtain ⟨p, q, hpq, hmem⟩ := prime_prefix_collision h
  rw [mem_divisibleBlocks, mem_divisibleBlocks] at hmem
  have hdvd := (hmem.mp ⟨p.property.pos, dvd_rfl⟩).2
  exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hdvd))

/-- **The coprime block language is not regular.** No finite automaton recognizes exactly the
binary words $0^m1^n$ with $m,n\in\mathbb N$ and $\gcd(m,n)=1$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 3, Exercise 3(l), p. 22,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks to
prove nonregularity for coprime block lengths. The proof here includes the cases of zero lengths. -/
theorem not_isRegular_coprimeBlocks : ¬coprimeBlocks.IsRegular := by
  intro h
  obtain ⟨p, q, hpq, hmem⟩ := prime_prefix_collision h
  rw [mem_coprimeBlocks, mem_coprimeBlocks] at hmem
  have hcop := (Nat.coprime_primes q.property p.property).mpr (mt Subtype.ext hpq.symm)
  exact (Nat.coprime_primes p.property p.property).mp (hmem.mpr hcop) rfl

end Cslib.Language
