/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Roots of unity congruent to one modulo a power of a prime

Let `ℓ` be a prime and `A` a ring in which `ℓ` is a left non-zero-divisor and `⋂ₛ ℓ ^ s A = 0`,
for instance `ℤ_[ℓ]` or the matrix ring `Matrix ι ι ℤ_[ℓ]`. If `ℓ ^ m ≥ 3`, an element `a` of `A`
with `a ^ n = 1` for some `n ≠ 0` and `a ≡ 1 mod ℓ ^ m` is `1`:

* `eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one`.

The bound is sharp: `-1 ∈ ℤ_[2]` is congruent to `1` modulo `2`. The proof reduces to `a ^ p = 1`
for a prime `p` and shows, from the binomial expansion of `(1 + ℓ ^ s y) ^ p`, that `ℓ ^ s ∣ a - 1`
implies `ℓ ^ (s + 1) ∣ a - 1` for `s ≥ m`.

Reference: B. Conrad, *Semistable reduction for abelian varieties*, seminar notes, Stanford,
http://math.stanford.edu/~conrad/mordellsem/Notes/L13.pdf: proof of Proposition 6.5, pp. 23–24
(`1 + N ℤ_ℓ` contains no nontrivial roots of unity for `N = ℓ` odd or `N = 4`).
-/

@[expose] public section

open Finset

variable {A : Type*} [Ring A]

-- A term of the binomial expansion of `(1 + ℓ ^ t * y) ^ p`, with the power of `ℓ` in front.
private theorem pow_mul_natCast_eq_pow_mul (ℓ t : ℕ) (y : A) (i N : ℕ) :
    ((ℓ : A) ^ t * y) ^ i * (N : A) = (ℓ : A) ^ (t * i) * ((N : A) * y ^ i) := by
  rw [((Nat.cast_commute ℓ y).pow_left t).mul_pow, ← pow_mul, mul_assoc, Nat.cast_comm]

-- The inductive step: if `(1 + ℓ ^ t * y) ^ p = 1`, then `ℓ ∣ y`.
private theorem natCast_dvd_of_one_add_pow_eq_one {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hreg : IsLeftRegular (ℓ : A)) {t : ℕ} (ht : 1 ≤ t) (htℓ : p = ℓ → 2 ≤ t * (ℓ - 1))
    {y : A} (h : (1 + (ℓ : A) ^ t * y) ^ p = 1) : (ℓ : A) ∣ y := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  rw [add_comm, (Commute.one_right _).add_pow, sum_range_succ', sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one,
    Nat.choose_one_right] at h
  have h0 := add_eq_right.mp h
  by_cases hpl : q + 2 = ℓ
  · have hS : (ℓ : A) ^ (t + 2) ∣ ∑ i ∈ range (q + 1),
        ((ℓ : A) ^ t * y) ^ (i + 1 + 1) * ((q + 2).choose (i + 1 + 1) : A) := by
      refine dvd_sum fun i hi => ?_
      rw [pow_mul_natCast_eq_pow_mul]
      rcases lt_or_ge i q with hiq | hiq
      · obtain ⟨c, hc⟩ : ℓ ∣ (q + 2).choose (i + 1 + 1) :=
          hpl ▸ (hpl ▸ hℓ).dvd_choose_self (by omega) (by omega)
        rw [hc, Nat.cast_mul, show (ℓ : A) ^ (t * (i + 1 + 1)) * ((ℓ : A) * c * y ^ (i + 1 + 1)) =
          (ℓ : A) ^ (t * (i + 1 + 1) + 1) * ((c : A) * y ^ (i + 1 + 1)) by
            rw [pow_succ (ℓ : A) (t * (i + 1 + 1))]; simp only [mul_assoc]]
        exact (pow_dvd_pow _ (by nlinarith)).mul_right _
      · have hiq : i = q := by have := mem_range.mp hi; omega
        subst hiq
        have h2 := htℓ hpl
        rw [← hpl, show i + 2 - 1 = i + 1 by omega] at h2
        exact (pow_dvd_pow _ (by nlinarith)).mul_right _
    have hd := (dvd_add_right hS).mp (h0 ▸ dvd_zero _)
    rw [hpl, mul_assoc, ← Nat.cast_comm, ← mul_assoc, ← pow_succ] at hd
    obtain ⟨c, hc⟩ := hd
    rw [pow_succ _ (t + 1), mul_assoc] at hc
    exact ⟨c, (hreg.pow (t + 1)).eq_iff.mp hc⟩
  · have hS : (ℓ : A) ^ (t + 1) ∣ ∑ i ∈ range (q + 1),
        ((ℓ : A) ^ t * y) ^ (i + 1 + 1) * ((q + 2).choose (i + 1 + 1) : A) := by
      refine dvd_sum fun i _ => ?_
      rw [pow_mul_natCast_eq_pow_mul]
      exact (pow_dvd_pow _ (by nlinarith)).mul_right _
    have hd := (dvd_add_right hS).mp (h0 ▸ dvd_zero _)
    rw [mul_assoc, ← Nat.cast_comm] at hd
    obtain ⟨c, hc⟩ := hd
    rw [pow_succ, mul_assoc] at hc
    have hc' := (hreg.pow t).eq_iff.mp hc
    have hb := Nat.gcd_eq_gcd_ab (q + 2) ℓ
    rw [((Nat.coprime_primes hp hℓ).mpr hpl).gcd_eq_one] at hb
    have hA := congrArg (fun z : ℤ => (z : A)) hb
    simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hA
    refine ⟨(Nat.gcdA (q + 2) ℓ : A) * c + (Nat.gcdB (q + 2) ℓ : A) * y, ?_⟩
    calc y = (((q + 2 : ℕ) : A) * (Nat.gcdA (q + 2) ℓ : A) + (ℓ : A) * (Nat.gcdB (q + 2) ℓ : A)) * y
          := by rw [← hA, one_mul]
      _ = (Nat.gcdA (q + 2) ℓ : A) * (((q + 2 : ℕ) : A) * y) +
            (ℓ : A) * ((Nat.gcdB (q + 2) ℓ : A) * y) := by
          rw [add_mul, ← (Int.cast_commute _ _).eq, mul_assoc, mul_assoc]
      _ = _ := by
          rw [hc', ← mul_assoc, (Int.cast_commute _ _).eq, mul_assoc, mul_add]

-- The case of a prime exponent: `ℓ ^ s ∣ a - 1` for every `s`.
private theorem eq_one_of_pow_prime_eq_one {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hreg : IsLeftRegular (ℓ : A)) (hsep : ∀ x : A, (∀ s : ℕ, (ℓ : A) ^ s ∣ x) → x = 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hmℓ : 2 ≤ m * (ℓ - 1)) {a : A} (ha : a ^ p = 1)
    (hdvd : (ℓ : A) ^ m ∣ a - 1) : a = 1 := by
  refine sub_eq_zero.mp (hsep _ fun s => ?_)
  induction s with
  | zero => simp
  | succ s ih =>
    rcases le_or_gt (s + 1) m with hs | hs
    · exact (pow_dvd_pow _ hs).trans hdvd
    · obtain ⟨y, hy⟩ := ih
      have hy' : (1 + (ℓ : A) ^ s * y) ^ p = 1 := by rw [← hy, add_sub_cancel, ha]
      obtain ⟨c, rfl⟩ := natCast_dvd_of_one_add_pow_eq_one hℓ hp hreg (by omega)
        (fun _ => hmℓ.trans (Nat.mul_le_mul_right _ (by omega))) hy'
      exact ⟨c, by rw [hy, pow_succ, mul_assoc]⟩

/-- **Roots of unity congruent to one modulo `ℓ ^ m`, `ℓ ^ m ≥ 3`, are trivial.** Let `ℓ` be a
prime and `A` a ring in which `ℓ` is a left non-zero-divisor and every element divisible by all
powers of `ℓ` is zero, and let `m` satisfy `ℓ ^ m ≥ 3`. If `a ∈ A` satisfies `a ^ n = 1` for some
`n ≠ 0` and `ℓ ^ m ∣ a - 1`, then `a = 1`.

For `A = ℤ_[ℓ]` this is the statement that `1 + ℓ ^ m ℤ_ℓ` contains no nontrivial roots of unity,
used in the proof of Conrad, *Semistable reduction for abelian varieties*, Proposition 6.5,
pp. 23–24, for `ℓ ^ m = ℓ` odd and `ℓ ^ m = 4`; for `A = Matrix ι ι ℤ_[ℓ]` it says that an element
of finite order of `GLₙ(ℤ_ℓ)` congruent to `1` modulo `ℓ ^ m` is `1`. The bound is sharp:
`-1 ∈ ℤ_[2]` has order `2` and is congruent to `1` modulo `2`.

It complements the commutative results
`IsLocalRing.eq_one_of_pow_eq_one_of_sub_one_mem_maximalIdeal` (an order `n` that is a unit) and
`IsDiscreteValuationRing.eq_one_of_pow_eq_one_of_mem_principalUnits` (a level above the valuation
of `n`): here `A` need not be commutative and no condition is put on `n`; for `A = ℤ_[ℓ]` it also
covers `ℓ` odd and `m = 1`, which neither of them covers. -/
theorem eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hreg : IsLeftRegular (ℓ : A)) (hsep : ∀ x : A, (∀ s : ℕ, (ℓ : A) ^ s ∣ x) → x = 0)
    {m : ℕ} (hm : 3 ≤ ℓ ^ m) {a : A} (hdvd : (ℓ : A) ^ m ∣ a - 1) {n : ℕ} (hn : n ≠ 0)
    (ha : a ^ n = 1) : a = 1 := by
  have h2 := hℓ.two_le
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm
    · exact h
  have hmℓ : 2 ≤ m * (ℓ - 1) := by
    by_contra hlt
    have h1 : m * (ℓ - 1) = 1 := by
      have := Nat.mul_le_mul hm1 (show 1 ≤ ℓ - 1 by omega); omega
    obtain ⟨rfl, h⟩ := mul_eq_one.mp h1
    obtain rfl : ℓ = 2 := by omega
    norm_num at hm
  have hpow : ∀ k : ℕ, (ℓ : A) ^ m ∣ a ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a ^ (k + 1) - 1 = (a ^ k - 1) * a + (a - 1) by
        rw [pow_succ, sub_mul, one_mul, sub_add_sub_cancel]]
      exact dvd_add (ih.mul_right a) hdvd
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · simpa using ha
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    obtain ⟨k, hk⟩ := n.minFac_dvd
    have hk0 : k ≠ 0 := by rintro rfl; exact hn (by simpa using hk)
    have hkn : k < n := by
      have := hp.two_le
      have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      nlinarith
    have hak : (a ^ k) ^ n.minFac = 1 := by rw [← pow_mul, mul_comm, ← hk, ha]
    exact ih k hkn hk0 (eq_one_of_pow_prime_eq_one hℓ hp hreg hsep hm1 hmℓ hak (hpow k))
