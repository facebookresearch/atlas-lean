/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularOverpartition
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DivisorCountParity
import Mathlib.Data.Nat.Factorization.Defs

/-!
# ℓ-regular overpartitions modulo four along families of primes

`regularOverpartition_mod_four_prime_family` proves the congruence for `ℓ ≡ 3 (mod 4)`
and a family of primes greater than two and congruent to three modulo four, when the last
prime does not divide `j`. Repeated primes are permitted. The argument has an odd exponent
at the last prime and is congruent to one modulo four. Its allowed divisors have even
cardinality: if `ℓ` divides the argument, the excluded divisors correspond to the divisors
of a quotient congruent to three modulo four. Counting overline choices reduces the
congruence to this parity, since only partitions with one distinct part size contribute
modulo four.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Theorem 5.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

private theorem count_mod_four_of_even_allowed (ℓ m : ℕ) (hm : m ≠ 0)
    (he : Even #{d ∈ m.divisors | ¬ ℓ ∣ d}) :
    Nat.ModEq 4 (regularOverpartitionCount ℓ m) 0 := by
  classical
  let R := {p : Nat.Partition m // ∀ a ∈ p.parts, ¬ ℓ ∣ a}
  let e : {O : Nat.Overpartition m // ∀ a ∈ O.toPartition.parts, ¬ ℓ ∣ a} ≃
      Σ p : R, p.1.parts.toFinset.powerset := {
    toFun O := ⟨⟨O.1.toPartition, O.2⟩, ⟨O.1.overlines, mem_powerset.mpr O.1.overlines_subset⟩⟩
    invFun x := ⟨⟨x.1.1, x.2.1, mem_powerset.mp x.2.2⟩, x.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have hcount : regularOverpartitionCount ℓ m = ∑ p : R, 2 ^ #p.1.parts.toFinset := by
    rw [regularOverpartitionCount, Nat.card_congr e, Nat.card_sigma]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe, card_powerset]
  let single (d : m.divisors) : Nat.Partition m :=
    Nat.Partition.ofSums m (Multiset.replicate (m / d.1) d.1) (by
      rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors d.2)])
  have hs (d : m.divisors) : (single d).parts = Multiset.replicate (m / d.1) d.1 := by
    change (Multiset.replicate (m / d.1) d.1).filter (· ≠ 0) = _
    apply Multiset.filter_eq_self.mpr
    intro a ha
    rw [Multiset.eq_of_mem_replicate ha]
    exact (Nat.pos_of_mem_divisors d.2).ne'
  have hc : #{p : R | #p.1.parts.toFinset = 1} = #{d ∈ m.divisors | ¬ ℓ ∣ d} := by
    symm
    apply card_bij (fun d hd => (⟨single ⟨d, (mem_filter.mp hd).1⟩, by
      intro a ha
      rw [hs] at ha
      rw [Multiset.eq_of_mem_replicate ha]
      exact (mem_filter.mp hd).2⟩ : R))
    · intro d hd
      have hpos := Nat.div_pos (Nat.divisor_le (mem_filter.mp hd).1)
        (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
      simp only [mem_filter, mem_univ, true_and]
      rw [hs, card_eq_one]
      refine ⟨d, ?_⟩
      ext a
      simp [hpos.ne']
    · intro a ha b hb hab
      have hpos := Nat.div_pos (Nat.divisor_le (mem_filter.mp ha).1)
        (Nat.pos_of_mem_divisors (mem_filter.mp ha).1)
      have h := congrArg (fun p : R => p.1.parts) hab
      rw [hs, hs] at h
      have hamem : a ∈ Multiset.replicate (m / a) a :=
        Multiset.mem_replicate.mpr ⟨hpos.ne', rfl⟩
      rw [h] at hamem
      exact Multiset.eq_of_mem_replicate hamem
    · intro p hp
      obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp hp).2
      have hall : ∀ x ∈ p.1.parts, x = a := by
        intro x hx
        have hx' : x ∈ p.1.parts.toFinset := Multiset.mem_toFinset.mpr hx
        rw [ha] at hx'
        exact mem_singleton.mp hx'
      have hamem : a ∈ p.1.parts := by
        apply Multiset.mem_toFinset.mp
        rw [ha]
        exact mem_singleton_self a
      have hrep : p.1.parts = Multiset.replicate (Multiset.card p.1.parts) a :=
        Multiset.eq_replicate_card.mpr hall
      have hsum : Multiset.card p.1.parts * a = m := by
        have h := p.1.parts_sum
        rw [hrep, Multiset.sum_replicate, smul_eq_mul] at h
        exact h
      have hapos := p.1.parts_pos hamem
      have hdvd : a ∣ m := Dvd.intro_left _ hsum
      refine ⟨a, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hm⟩, p.2 a hamem⟩, ?_⟩
      apply Subtype.ext
      apply Nat.Partition.ext
      change (single ⟨a, _⟩).parts = p.1.parts
      rw [hs, Nat.div_eq_of_eq_mul_left hapos hsum.symm, ← hrep]
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset R)
    (fun p => #p.1.parts.toFinset = 1) (fun p => 2 ^ #p.1.parts.toFinset)
  have hone : ∑ p : R with #p.1.parts.toFinset = 1, 2 ^ #p.1.parts.toFinset =
      2 * #{d ∈ m.divisors | ¬ ℓ ∣ d} := by
    rw [sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2, pow_one]),
      sum_const, smul_eq_mul, mul_comm, hc]
  have hrest : 4 ∣ ∑ p : R with ¬ #p.1.parts.toFinset = 1, 2 ^ #p.1.parts.toFinset := by
    apply dvd_sum
    intro p hp
    have hne : #p.1.parts.toFinset ≠ 1 := (mem_filter.mp hp).2
    have hnzero : #p.1.parts.toFinset ≠ 0 := by
      intro hzero
      rw [card_eq_zero, Multiset.toFinset_eq_empty] at hzero
      apply hm
      rw [← p.1.parts_sum, hzero, Multiset.sum_zero]
    have hge : 2 ≤ #p.1.parts.toFinset := by omega
    exact (by norm_num : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 hge
  rw [hcount, ← hsplit, hone]
  apply Nat.modEq_zero_iff_dvd.mpr
  apply dvd_add _ hrest
  obtain ⟨a, ha⟩ := he
  rw [ha]
  exact ⟨a, by ring⟩

private theorem nonsquare_of_mod_four (m : ℕ) (hm : Nat.ModEq 4 m 3) :
    ¬ IsSquare m := by
  rintro ⟨a, ha⟩
  have h : (a % 4) * (a % 4) % 4 = 3 := by
    have hmod : m % 4 = 3 := hm
    rw [ha, Nat.mul_mod] at hmod
    exact hmod
  have hlt := Nat.mod_lt a (by decide : 0 < 4)
  generalize a % 4 = r at h hlt
  interval_cases r <;> norm_num at h

private theorem even_allowed_divisors (ℓ m : ℕ) (hℓ : Nat.ModEq 4 ℓ 3)
    (hm : Nat.ModEq 4 m 1) (hsq : ¬ IsSquare m) :
    Even #{d ∈ m.divisors | ¬ ℓ ∣ d} := by
  have hm0 : m ≠ 0 := by intro h; simp [h, Nat.ModEq] at hm
  have hℓ0 : ℓ ≠ 0 := by intro h; simp [h, Nat.ModEq] at hℓ
  have hall := Nat.even_card_divisors_of_not_isSquare hsq
  by_cases hd : ℓ ∣ m
  · have hq : Nat.ModEq 4 (m / ℓ) 3 := by
      have he : Nat.ModEq 4 (3 * (m / ℓ)) 1 := by
        have h := hℓ.symm.mul_right (m / ℓ)
        rw [Nat.mul_div_cancel' hd] at h
        exact h.trans hm
      have hlt := Nat.mod_lt (m / ℓ) (by decide : 0 < 4)
      change (3 * (m / ℓ)) % 4 = 1 at he
      rw [Nat.mul_mod] at he
      change m / ℓ % 4 = 3
      omega
    have hbad : #{d ∈ m.divisors | ℓ ∣ d} = #(m / ℓ).divisors := by
      symm
      apply card_bij (fun d _ => ℓ * d)
      · intro d hd'
        rw [mem_filter]
        exact ⟨Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_left ℓ (Nat.dvd_of_mem_divisors hd')).trans
            (by rw [Nat.mul_div_cancel' hd]), hm0⟩, dvd_mul_right ℓ d⟩
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hℓ0) hab
      · intro d hd'
        obtain ⟨hdiv, hℓd⟩ := mem_filter.mp hd'
        refine ⟨d / ℓ, Nat.mem_divisors.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hℓd⟩
        · rw [Nat.dvd_div_iff_mul_dvd hd, Nat.mul_div_cancel' hℓd]
          exact Nat.dvd_of_mem_divisors hdiv
        · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)
            (Nat.pos_of_ne_zero hℓ0)).ne'
    obtain ⟨a, ha⟩ := hall
    obtain ⟨b, hb⟩ := Nat.even_card_divisors_of_not_isSquare (nonsquare_of_mod_four _ hq)
    have hsplit := card_filter_add_card_filter_not (s := m.divisors) (fun d => ℓ ∣ d)
    rw [hbad] at hsplit
    refine ⟨a - b, ?_⟩
    omega
  · have hf : {d ∈ m.divisors | ¬ ℓ ∣ d} = m.divisors :=
      filter_true_of_mem fun d hd' h => hd (h.trans (Nat.dvd_of_mem_divisors hd'))
    simpa only [hf] using hall

private theorem prime_family_nonsquare (n k j : ℕ) (ps : Fin (k + 1) → ℕ)
    (hps : ∀ i, (ps i).Prime ∧ 2 < ps i ∧ Nat.ModEq 4 (ps i) 3)
    (hj : ¬ Nat.ModEq (ps (Fin.last k)) j 0) :
    ¬ IsSquare ((∏ i : Fin k, (ps i.castSucc) ^ 2) * ps (Fin.last k) *
      (ps (Fin.last k) * (4 * n + 1) + 4 * j)) := by
  let p := ps (Fin.last k)
  let S := ∏ i : Fin k, ps i.castSucc
  let B := p * (4 * n + 1) + 4 * j
  have hp : p.Prime := (hps (Fin.last k)).1
  have hp2 : 2 < p := (hps (Fin.last k)).2.1
  have hS : S ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hps i.castSucc).1.ne_zero
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hnot : ¬ p ∣ B := by
    intro h
    have h4j : p ∣ 4 * j :=
      (Nat.dvd_add_right (dvd_mul_right p (4 * n + 1))).mp h
    apply hj
    apply Nat.modEq_zero_iff_dvd.mpr
    refine (hp.dvd_mul.mp h4j).resolve_left ?_
    intro h4
    have ht : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using h4 : p ∣ 2 ^ 2)
    have := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega
  rw [Finset.prod_pow]
  change ¬ IsSquare (S ^ 2 * p * B)
  intro hsq
  have he := Nat.isSquare_iff_even_factorization.mp hsq p hp
  have hf : (S ^ 2 * p * B).factorization p = 2 * S.factorization p + 1 := by
    simp only [Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hS) hp.ne_zero) hB,
      Nat.factorization_mul (pow_ne_zero 2 hS) hp.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnot,
      add_zero]
  rw [hf] at he
  obtain ⟨a, ha⟩ := he
  omega

/--
**$\ell$-regular overpartitions vanish modulo $4$ along families of primes.** For a natural
number $\ell$, let $A_\ell(m)$ be the number of overpartitions of $m$ with no part divisible by
$\ell$. Let $\ell \equiv 3 \pmod 4$, let $k$, $n$ and $j$ be natural numbers, and let
$p_1, \dots, p_{k+1}$ be primes, not necessarily distinct, each greater than $2$ and congruent
to $3$ modulo $4$. If $j \not\equiv 0 \pmod{p_{k+1}}$, then
$$A_\ell\big(p_1^2 \cdots p_k^2 \, p_{k+1} \, (p_{k+1}(4n + 1) + 4j)\big) \equiv 0 \pmod 4.$$

The paper takes $j$ to be an integer; here $j$ is a natural number.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Theorem 5.
-/
public theorem regularOverpartition_mod_four_prime_family
    (ℓ n k j : ℕ) (hℓ : Nat.ModEq 4 ℓ 3)
    (ps : Fin (k + 1) → ℕ)
    (hps : ∀ i, (ps i).Prime ∧ 2 < ps i ∧ Nat.ModEq 4 (ps i) 3)
    (hj : ¬ Nat.ModEq (ps (Fin.last k)) j 0) :
    Nat.ModEq 4
      (regularOverpartitionCount ℓ
        ((∏ i : Fin k, (ps i.castSucc) ^ 2) *
          ps (Fin.last k) *
          (ps (Fin.last k) * (4 * n + 1) + 4 * j)))
      0
    := by
  have hm0 : (∏ i : Fin k, (ps i.castSucc) ^ 2) * ps (Fin.last k) *
      (ps (Fin.last k) * (4 * n + 1) + 4 * j) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (hps i.castSucc).1.ne_zero
      · exact (hps (Fin.last k)).1.ne_zero
    · have hp := (hps (Fin.last k)).1.pos
      positivity
  apply count_mod_four_of_even_allowed ℓ _ hm0
  apply even_allowed_divisors ℓ _ hℓ ?_ (prime_family_nonsquare n k j ps hps hj)
  have hprod : Nat.ModEq 4 (∏ i : Fin k, (ps i.castSucc) ^ 2) 1 := by
    apply Nat.ModEq.prod_one
    intro i _
    exact ((hps i.castSucc).2.2.pow 2).trans (by decide)
  have hp := (hps (Fin.last k)).2.2
  have hfour (a : ℕ) : Nat.ModEq 4 (4 * a) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 a)
  have hB : Nat.ModEq 4 (ps (Fin.last k) * (4 * n + 1) + 4 * j) 3 := by
    simpa only [zero_add, mul_one, add_zero] using
      (hp.mul ((hfour n).add (Nat.ModEq.refl 1))).add (hfour j)
  exact ((hprod.mul hp).mul hB).trans (by decide)

end

end MetaMathlibExt
