/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SPerfect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# S-perfect numbers from prime factors and prime powers

Every integer with at least two distinct prime factors is `S`-perfect for some finite set `S`
with `#S ≤ τ(n) - 2`, where `τ` counts divisors; no prime power is `S`-perfect for any `S`.

## References

* Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
  Article 24.7.5, Proposition 3 (`jis-2024-24.7.5-prop-3`).
-/

namespace MetaMathlibExt

namespace exists_finset_isSPerfect_and_not_isSPerfect_of_isPrimePow

/-- No integer whose absolute value is a prime power is `S`-perfect for any `S`.

Adapted from `MetaMathlibExt.not_isSPerfect_prime` in
`MathlibExt/NumberTheory/SPerfect.lean`, generalized from primes to prime powers. -/
private theorem not_isSPerfect_of_isPrimePow (n : ℤ) (hPow : IsPrimePow n.natAbs)
    (S : Set ℤ) : ¬ IsSPerfect S n := by
  rintro ⟨-, lam, _, hEq⟩
  obtain ⟨p, k, hpPrime, hkPos, hkEq⟩ := (isPrimePow_nat_iff n.natAbs).mp hPow
  have hp2 : 2 ≤ p := hpPrime.two_le
  have hpdvd : p ∣ n.natAbs := by
    rw [← hkEq]
    exact dvd_pow_self p (ne_of_gt hkPos)
  have hpn : (p : ℤ) ∣ n := Int.ofNat_dvd_left.mpr hpdvd
  have hsum : (p : ℤ) ∣ ∑ d ∈ n.natAbs.properDivisors.erase 1, lam d * d := by
    apply Finset.dvd_sum
    intro d hd
    rw [Finset.mem_erase] at hd
    obtain ⟨hd1, hdmem⟩ := hd
    rw [Nat.mem_properDivisors] at hdmem
    obtain ⟨hddvd, _⟩ := hdmem
    have hdpk : d ∣ p ^ k := by rw [hkEq]; exact hddvd
    obtain ⟨j, _, hdj⟩ := (Nat.dvd_prime_pow hpPrime).mp hdpk
    have hj0 : j ≠ 0 := by
      intro hj0
      rw [hj0, pow_zero] at hdj
      exact hd1 hdj
    have hpd : p ∣ d := by
      rw [hdj]
      exact dvd_pow_self p hj0
    have hpdZ : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
    exact dvd_trans hpdZ (dvd_mul_left (d : ℤ) (lam d))
  have h1 : (p : ℤ) ∣ 1 := by
    have hsub : (p : ℤ) ∣ n - ∑ d ∈ n.natAbs.properDivisors.erase 1, lam d * d :=
      dvd_sub hpn hsum
    have hEq' : n - ∑ d ∈ n.natAbs.properDivisors.erase 1, lam d * d = 1 := by
      omega
    rw [hEq'] at hsub
    exact hsub
  have hnat : (p : ℤ).natAbs ∣ 1 := (Int.ofNat_dvd_right.mp h1)
  rw [Int.natAbs_natCast] at hnat
  have hp1 : p = 1 := Nat.dvd_one.mp hnat
  omega

/-- Every integer with at least two distinct prime factors is `S`-perfect for some finite `S`
with `#S ≤ τ(n) - 2`. -/
private theorem exists_finset_isSPerfect_of_two_primes (n : ℤ)
    (hcard : 1 < n.natAbs.primeFactors.card) :
    ∃ S : Finset ℤ, S.card ≤ n.natAbs.divisors.card - 2 ∧ IsSPerfect (S : Set ℤ) n := by
  obtain ⟨p, hpMem, q, hqMem, hpq⟩ := Finset.one_lt_card.mp hcard
  rw [Nat.mem_primeFactors] at hpMem hqMem
  obtain ⟨hpPrime, hpDvd, hN0⟩ := hpMem
  obtain ⟨hqPrime, hqDvd, _⟩ := hqMem
  have hp2 : 2 ≤ p := hpPrime.two_le
  have hq2 : 2 ≤ q := hqPrime.two_le
  have hNpos : 0 < n.natAbs := Nat.pos_of_ne_zero hN0
  have hple : p ≤ n.natAbs := Nat.le_of_dvd hNpos hpDvd
  have hqle : q ≤ n.natAbs := Nat.le_of_dvd hNpos hqDvd
  have h1N : 1 < n.natAbs := lt_of_lt_of_le (by omega : 1 < p) hple
  have hpNe : p ≠ n.natAbs := by
    intro hEq
    have hqdvd : q ∣ p := by rw [← hEq] at hqDvd; exact hqDvd
    have hqp : p = q := (hpPrime.dvd_iff_eq (by omega : q ≠ 1)).mp hqdvd
    exact hpq hqp
  have hqNe : q ≠ n.natAbs := by
    intro hEq
    have hpdvd : p ∣ q := by rw [← hEq] at hpDvd; exact hpDvd
    have hpq' : q = p := (hqPrime.dvd_iff_eq (by omega : p ≠ 1)).mp hpdvd
    exact hpq hpq'.symm
  have hplt : p < n.natAbs := lt_of_le_of_ne hple hpNe
  have hqlt : q < n.natAbs := lt_of_le_of_ne hqle hqNe
  have hpMemD : p ∈ n.natAbs.properDivisors.erase 1 := by
    rw [Finset.mem_erase]
    exact ⟨hpPrime.ne_one, Nat.mem_properDivisors.mpr ⟨hpDvd, hplt⟩⟩
  have hqMemD : q ∈ n.natAbs.properDivisors.erase 1 := by
    rw [Finset.mem_erase]
    exact ⟨hqPrime.ne_one, Nat.mem_properDivisors.mpr ⟨hqDvd, hqlt⟩⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpPrime hqPrime).mpr hpq
  obtain ⟨a, b, hab⟩ := hcop.isCoprime
  let A : ℤ := a * (n - 1)
  let B : ℤ := b * (n - 1)
  have hBez : A * (p : ℤ) + B * (q : ℤ) = n - 1 := by
    simp only [A, B]
    calc (a * (n - 1)) * (p : ℤ) + (b * (n - 1)) * (q : ℤ)
        = (n - 1) * (a * (p : ℤ) + b * (q : ℤ)) := by ring
      _ = (n - 1) * 1 := by rw [hab]
      _ = n - 1 := by ring
  let lam : ℕ → ℤ := fun d => if d = p then A else if d = q then B else 0
  have hcardD : (n.natAbs.properDivisors.erase 1).card =
      n.natAbs.divisors.card - 2 := by
    have h1mem : 1 ∈ n.natAbs.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨one_dvd _, h1N⟩
    have hce : (n.natAbs.properDivisors.erase 1).card =
        n.natAbs.properDivisors.card - 1 :=
      Finset.card_erase_of_mem h1mem
    have hins : insert n.natAbs n.natAbs.properDivisors = n.natAbs.divisors :=
      Nat.insert_self_properDivisors hN0
    have hci : (insert n.natAbs n.natAbs.properDivisors).card =
        n.natAbs.properDivisors.card + 1 :=
      Finset.card_insert_of_notMem Nat.self_notMem_properDivisors
    rw [hins] at hci
    omega
  have hcard_le : ((n.natAbs.properDivisors.erase 1).image lam).card ≤
      (n.natAbs.properDivisors.erase 1).card := Finset.card_image_le
  refine ⟨(n.natAbs.properDivisors.erase 1).image lam, by omega, h1N, lam, ?_, ?_⟩
  · intro d hd
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem lam hd)
  · have hsub : ({p, q} : Finset ℕ) ⊆ n.natAbs.properDivisors.erase 1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpMemD
      · exact hqMemD
    have hvan : ∀ x ∈ n.natAbs.properDivisors.erase 1,
        x ∉ ({p, q} : Finset ℕ) → lam x * (x : ℤ) = 0 := by
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [lam, hx.1, hx.2, ite_false, zero_mul]
    have hEqSum : ∑ x ∈ ({p, q} : Finset ℕ), lam x * (x : ℤ) =
        ∑ x ∈ n.natAbs.properDivisors.erase 1, lam x * (x : ℤ) :=
      Finset.sum_subset hsub hvan
    have hpair : ∑ x ∈ ({p, q} : Finset ℕ), lam x * (x : ℤ) =
        A * (p : ℤ) + B * (q : ℤ) := by
      rw [Finset.sum_pair hpq]
      simp only [lam, ite_true, ite_false, hpq, Ne.symm hpq]
    have hsum : ∑ x ∈ n.natAbs.properDivisors.erase 1, lam x * (x : ℤ) = n - 1 := by
      rw [← hEqSum, hpair]
      exact hBez
    omega

end exists_finset_isSPerfect_and_not_isSPerfect_of_isPrimePow

@[expose] public section

open exists_finset_isSPerfect_and_not_isSPerfect_of_isPrimePow in
/-- Integers with at least two distinct prime factors are `S`-perfect for some
finite `S` with `#S ≤ τ(n) - 2`; prime powers are never `S`-perfect.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Proposition 3 (`jis-2024-24.7.5-prop-3`). "At least two prime
factors" is read as at least two distinct prime factors, as the second claim
(prime powers) requires. -/
public theorem exists_finset_isSPerfect_and_not_isSPerfect_of_isPrimePow :
    (∀ n : ℤ, 1 < n.natAbs.primeFactors.card →
      ∃ S : Finset ℤ, S.card ≤ n.natAbs.divisors.card - 2 ∧ IsSPerfect (S : Set ℤ) n) ∧
    (∀ n : ℤ, IsPrimePow n.natAbs → ∀ S : Set ℤ, ¬ IsSPerfect S n) := by
  exact ⟨exists_finset_isSPerfect_of_two_primes, not_isSPerfect_of_isPrimePow⟩

end

end MetaMathlibExt
