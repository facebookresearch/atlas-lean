/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.EulerPrime

/-!
# Steuerwald's theorem on the exponents of an odd perfect number

We prove that an odd perfect number has a prime divisor whose exponent is even and different
from `2`; that is, the even exponents in Euler's form of an odd perfect number cannot all equal `2`.

The proof first reads off from `euler_odd_perfect_form` that exactly one prime `q` has an odd
exponent and that `q ≡ 1 (mod 4)`. It then assumes that all other exponents equal `2`, so that
`r ^ 2 + r + 1 ∣ 2 * N` for every prime divisor `r ≠ q` of `N`. If `3 ∣ N`, a short chain of such
primes gives three distinct prime divisors `r` of `N` with `3 ∣ r ^ 2 + r + 1`, so `27 ∣ N`,
contradicting that the exponent of `3` is `2`. If `3 ∤ N`, all prime divisors other than `q` are
`2 (mod 3)` and `q` is `1 (mod 3)`, and comparing the smallest prime divisor `a ≠ q`, the number
`a ^ 2 + a + 1` and `(q + 1) / 2` gives a contradiction.

## References

* Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24 (2024),
  Article A114, Lemma 1 (iv).
* Jonathan Pearlman, *Necessary Conditions for the Non-existence of Odd Perfect Numbers*, honors
  thesis, University of California San Diego (2005), Theorem 0 and the "Rule of 3's"; the
  argument below follows this exposition, with a size comparison in place of its appeal to a lemma
  of Brauer.
* R. Steuerwald, *Verschärfung einer notwendigen Bedingung für die Existenz einer ungeraden
  vollkommenen Zahl*, Sitzungsberichte der Bayerischen Akademie der Wissenschaften (1937).
-/

namespace MetaMathlibExt

open Finset

namespace oddPerfect_steuerwald

/-- The sum of the divisors of `p ^ k`, as a geometric sum. -/
private abbrev G (p k : ℕ) : ℕ := ∑ i ∈ range (k + 1), p ^ i

private lemma G_two (r : ℕ) : G r 2 = r ^ 2 + r + 1 := by
  simp [G, sum_range_succ]
  ring

private lemma one_add_dvd_G (p m : ℕ) : 1 + p ∣ G p (2 * m + 1) := by
  induction m with
  | zero => simp [G, sum_range_succ, add_comm]
  | succ m ih =>
    have e : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 1 + 1 := by ring
    have h : G p (2 * (m + 1) + 1) = G p (2 * m + 1) + p ^ (2 * m + 2) * (1 + p) := by
      simp only [G]
      rw [e, sum_range_succ, sum_range_succ]
      ring
    rw [h]
    exact dvd_add ih (dvd_mul_left _ _)

/-- If every prime factor of `m` is `2 (mod 3)` and at least `B`, `m ≡ 1 (mod 3)` and `m > 1`, then
`B * B ≤ m`. -/
private lemma sq_le_of_mod_three {B m : ℕ} (hp : ∀ p, p.Prime → p ∣ m → p % 3 = 2 ∧ B ≤ p)
    (hm : m % 3 = 1) (hm1 : 1 < m) : B * B ≤ m := by
  obtain ⟨t, ht, htm⟩ : ∃ t, t.Prime ∧ t ∣ m := ⟨m.minFac, Nat.minFac_prime (by omega),
    Nat.minFac_dvd m⟩
  obtain ⟨ht3, htB⟩ := hp t ht htm
  obtain ⟨m', hm'⟩ := htm
  subst hm'
  have hm'3 : m' % 3 = 2 := by
    rw [Nat.mul_mod, ht3] at hm
    omega
  have hm'1 : m' ≠ 1 := by omega
  have hm'0 : m' ≠ 0 := by omega
  obtain ⟨t', ht', ht'm⟩ : ∃ t', t'.Prime ∧ t' ∣ m' := ⟨m'.minFac, Nat.minFac_prime hm'1,
    Nat.minFac_dvd m'⟩
  obtain ⟨-, ht'B⟩ := hp t' ht' (dvd_mul_of_dvd_right ht'm t)
  exact Nat.mul_le_mul htB (ht'B.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) ht'm))

private lemma prod_G_eq {N : ℕ} (hperf : N.Perfect) :
    ∏ p ∈ N.primeFactors, G p (N.factorization p) = 2 * N := by
  have hN : 0 < N := hperf.2
  have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hN).mp hperf
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hN.ne'] at h
  simpa using h

/-- Euler's form of an odd perfect number, in terms of the factorization: exactly one prime has an
odd exponent, and it is `1 (mod 4)`. -/
private lemma euler_form {N : ℕ} (hodd : Odd N) (hperf : N.Perfect) :
    ∃ q ∈ N.primeFactors, Odd (N.factorization q) ∧ q % 4 = 1 ∧
      ∀ p ∈ N.primeFactors, p ≠ q → Even (N.factorization p) := by
  obtain ⟨q, k, m, hq, hN, hq4, hk4, hcop⟩ := euler_odd_perfect_form N hodd hperf
  have hN0 : N ≠ 0 := hperf.2.ne'
  have hm0 : m ≠ 0 := by rintro rfl; apply hN0; rw [hN]; simp
  have hqm : ¬ q ∣ m := (Nat.Prime.coprime_iff_not_dvd hq).1 hcop
  have hk4' : k % 4 = 1 := hk4
  have hfac : ∀ p, N.factorization p = k * q.factorization p + 2 * m.factorization p := by
    intro p
    rw [hN, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hm0),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow]
    simp
  have hvq : N.factorization q = k := by
    rw [hfac, hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqm]
    simp
  have hvp : ∀ p, p ≠ q → N.factorization p = 2 * m.factorization p := by
    intro p hp
    rw [hfac, hq.factorization]
    simp [Ne.symm hp]
  refine ⟨q, Nat.mem_primeFactors.2 ⟨hq, ?_, hN0⟩, ?_, hq4, fun p _ hp => ?_⟩
  · rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
  · rw [hvq]; exact Nat.odd_iff.2 (by omega)
  · rw [hvp p hp]; exact even_two_mul _

end oddPerfect_steuerwald

open oddPerfect_steuerwald in
/-- **Steuerwald's theorem on odd perfect numbers.** If $N$ is an odd perfect number, then $N$ has
a prime divisor whose exponent in the prime factorization of $N$ is even and different from $2$.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (iv) (`integers-2024-A114-lem-1`). -/
public theorem oddPerfect_exists_even_factorization_ne_two (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) :
    ∃ p ∈ N.primeFactors, Even (N.factorization p) ∧ N.factorization p ≠ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq, hqodd, hq4, hothers⟩ := euler_form hodd hperf
  have hN0 : N ≠ 0 := hperf.2.ne'
  have hNodd : N % 2 = 1 := Nat.odd_iff.mp hodd
  have hv2 : ∀ p ∈ N.primeFactors, p ≠ q → N.factorization p = 2 := fun p hp hpq =>
    hcon p hp (hothers p hp hpq)
  have hprod := prod_G_eq hperf
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq5 : 5 ≤ q := by have := hqprime.two_le; omega
  have hmemN : ∀ t, t.Prime → t ∣ N → t ∈ N.primeFactors := fun t ht h =>
    Nat.mem_primeFactors.2 ⟨ht, h, hN0⟩
  have hpodd : ∀ r ∈ N.primeFactors, r % 2 = 1 := by
    intro r hr
    by_contra h
    have h2 : 2 ∣ r := by omega
    have := dvd_trans h2 (Nat.dvd_of_mem_primeFactors hr)
    omega
  -- `r ^ 2 + r + 1 ∣ 2 * N` for the primes `r ≠ q`
  have hsq : ∀ r ∈ N.primeFactors, r ≠ q → r ^ 2 + r + 1 ∣ 2 * N := by
    intro r hr hrq
    have := hprod ▸ Finset.dvd_prod_of_mem (fun p => G p (N.factorization p)) hr
    simpa only [hv2 r hr hrq, G_two] using this
  have hodd_dvd : ∀ t M : ℕ, M % 2 = 1 → t ∣ M → t ∣ 2 * N → t ∣ N := by
    intro t M hM htM ht2
    have h2 : ¬ 2 ∣ t := fun h => by have := dvd_trans h htM; omega
    exact Nat.Coprime.dvd_of_dvd_mul_left
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).symm ht2
  have hstep : ∀ r ∈ N.primeFactors, r ≠ q → ∀ t, t ∣ r ^ 2 + r + 1 → t ∣ N := by
    intro r hr hrq t ht
    have hr2 : r % 2 = 1 := hpodd r hr
    have hM : (r ^ 2 + r + 1) % 2 = 1 := by simp [Nat.add_mod, Nat.pow_mod, hr2]
    exact hodd_dvd t _ hM ht (dvd_trans ht (hsq r hr hrq))
  -- `q + 1 = 2 * h` with `h ∣ N`
  have hq1 : ∃ h, q + 1 = 2 * h ∧ h ∣ N := by
    obtain ⟨m, hm⟩ := hqodd
    have h1 : 1 + q ∣ 2 * N := by
      have := hprod ▸ Finset.dvd_prod_of_mem (fun p => G p (N.factorization p)) hq
      refine dvd_trans ?_ this
      simp only [hm]
      exact one_add_dvd_G q m
    refine ⟨(q + 1) / 2, by omega, ?_⟩
    have h2 : 2 * ((q + 1) / 2) ∣ 2 * N := by
      have : 2 * ((q + 1) / 2) = 1 + q := by omega
      rwa [this]
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  by_cases h3 : 3 ∣ N
  · -- the case `3 ∣ N`
    have h3pf : 3 ∈ N.primeFactors := hmemN 3 Nat.prime_three h3
    have h3q : 3 ≠ q := by
      intro h
      subst h
      omega
    have hcnt : ∀ a b c : ℕ, a ∈ N.primeFactors → b ∈ N.primeFactors → c ∈ N.primeFactors →
        a ≠ q → b ≠ q → c ≠ q → a ≠ b → a ≠ c → b ≠ c → 3 ∣ a ^ 2 + a + 1 →
        3 ∣ b ^ 2 + b + 1 → 3 ∣ c ^ 2 + c + 1 → False := by
      intro a b c ha hb hc haq hbq hcq hab hac hbc h3a h3b h3c
      have hsub : ({a, b, c} : Finset ℕ) ⊆ N.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hd := hprod ▸ Finset.prod_dvd_prod_of_subset _ _
        (fun p => G p (N.factorization p)) hsub
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, hv2 a ha haq,
        hv2 b hb hbq, hv2 c hc hcq, G_two, G_two, G_two] at hd
      obtain ⟨x, hx⟩ := h3a
      obtain ⟨y, hy⟩ := h3b
      obtain ⟨z, hz⟩ := h3c
      rw [hx, hy, hz] at hd
      have h27 : 27 ∣ 2 * N := dvd_trans ⟨x * y * z, by ring⟩ hd
      have h27' : 3 ^ 3 ∣ N := by norm_num; omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hN0).1 h27'
      have := hv2 3 h3pf h3q
      omega
    have h13 : 13 ∈ N.primeFactors :=
      hmemN 13 (by norm_num) (hstep 3 h3pf h3q 13 (by norm_num))
    have hfin7 : (q = 13 ∨ q = 97) → 7 ∈ N.primeFactors → False := by
      intro hq' h7
      have h7q : 7 ≠ q := by omega
      have h19 : 19 ∈ N.primeFactors :=
        hmemN 19 (by norm_num) (hstep 7 h7 h7q 19 (by norm_num))
      have h127 : 127 ∈ N.primeFactors :=
        hmemN 127 (by norm_num) (hstep 19 h19 (by omega) 127 (by norm_num))
      exact hcnt 7 19 127 h7 h19 h127 h7q (by omega) (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨h, hh, hhN⟩ := hq1
    by_cases hq13 : q = 13
    · have : h = 7 := by omega
      subst this
      exact hfin7 (Or.inl hq13) (hmemN 7 (by norm_num) hhN)
    by_cases hq97 : q = 97
    · have : h = 49 := by omega
      subst this
      exact hfin7 (Or.inr hq97) (hmemN 7 (by norm_num) (dvd_trans ⟨7, by norm_num⟩ hhN))
    by_cases hq61 : q = 61
    · have : h = 31 := by omega
      subst this
      have h31 := hmemN 31 (by norm_num) hhN
      have h331 : 331 ∈ N.primeFactors :=
        hmemN 331 (by norm_num) (hstep 31 h31 (by omega) 331 (by norm_num))
      exact hcnt 13 31 331 h13 h31 h331 (by omega) (by omega) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h61 : 61 ∈ N.primeFactors :=
        hmemN 61 (by norm_num) (hstep 13 h13 (by omega) 61 (by norm_num))
      have h97 : 97 ∈ N.primeFactors :=
        hmemN 97 (by norm_num) (hstep 61 h61 (by omega) 97 (by norm_num))
      exact hcnt 13 61 97 h13 h61 h97 (by omega) (by omega) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- the case `3 ∤ N`
    have hmod : ∀ r ∈ N.primeFactors, r ≠ q → r % 3 = 2 := by
      intro r hr hrq
      have hrN : r ∣ N := Nat.dvd_of_mem_primeFactors hr
      have hr3 : r % 3 ≠ 0 := fun h => h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hrN)
      by_contra hne
      have h1 : r % 3 = 1 := by omega
      obtain ⟨k, hk⟩ : ∃ k, r = 3 * k + 1 := ⟨r / 3, by omega⟩
      exact h3 (hstep r hr hrq 3 ⟨3 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩)
    obtain ⟨h, hh, hhN⟩ := hq1
    have hq3 : q % 3 = 1 := by
      have h0 : q % 3 ≠ 0 := fun hc =>
        h3 (dvd_trans (Nat.dvd_of_mod_eq_zero hc) (Nat.dvd_of_mem_primeFactors hq))
      by_contra hne
      have h2 : q % 3 = 2 := by omega
      have : 3 ∣ 2 * N := dvd_trans (by omega : 3 ∣ 2 * h) (mul_dvd_mul_left 2 hhN)
      omega
    have hh3 : h % 3 = 1 := by omega
    have hh1 : 1 < h := by omega
    have hqh : ∀ t, t.Prime → t ∣ h → t ∈ N.primeFactors ∧ t ≠ q := by
      intro t ht hth
      refine ⟨hmemN t ht (dvd_trans hth hhN), fun htq => ?_⟩
      rw [htq] at hth
      have h1 : q ∣ q + 1 := by rw [hh]; exact Dvd.dvd.mul_left hth 2
      have := (Nat.dvd_add_right (dvd_refl q)).1 h1
      exact absurd (Nat.dvd_one.1 this) (by omega)
    obtain ⟨r0, hr0, hr0h⟩ : ∃ r0, r0.Prime ∧ r0 ∣ h :=
      ⟨h.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd h⟩
    obtain ⟨a, ha_mem, ha_le_all⟩ : ∃ a ∈ N.primeFactors.erase q,
        ∀ r ∈ N.primeFactors.erase q, a ≤ r := by
      have hne : (N.primeFactors.erase q).Nonempty :=
        ⟨r0, Finset.mem_erase.2 ⟨(hqh r0 hr0 hr0h).2, (hqh r0 hr0 hr0h).1⟩⟩
      exact ⟨_, Finset.min'_mem _ hne, fun r hr => Finset.min'_le _ r hr⟩
    obtain ⟨haq, ha_pf⟩ := Finset.mem_erase.1 ha_mem
    have ha_le : ∀ r ∈ N.primeFactors, r ≠ q → a ≤ r := fun r hr hrq =>
      ha_le_all r (Finset.mem_erase.2 ⟨hrq, hr⟩)
    have ha_prime := Nat.prime_of_mem_primeFactors ha_pf
    have ha3 := hmod a ha_pf haq
    have ha2 := hpodd a ha_pf
    have ha5 : 5 ≤ a := by have := ha_prime.two_le; omega
    have hs1N : a ^ 2 + a + 1 ∣ N := hstep a ha_pf haq _ dvd_rfl
    have hs1mod : (a ^ 2 + a + 1) % 3 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
      have : a ^ 2 + a + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
      omega
    have hand : ¬ a ∣ a ^ 2 + a + 1 := by
      intro hd
      have h1 : a ∣ a ^ 2 + a := ⟨a + 1, by ring⟩
      have := (Nat.dvd_add_right h1).1 hd
      exact absurd (Nat.dvd_one.1 this) (by omega)
    have hs1pos : 0 < a ^ 2 + a + 1 := by positivity
    obtain ⟨w, m, hsm, hqm⟩ : ∃ w m, q ^ w * m = a ^ 2 + a + 1 ∧ ¬ q ∣ m :=
      ⟨_, _, Nat.ordProj_mul_ordCompl_eq_self _ q, Nat.not_dvd_ordCompl hqprime hs1pos.ne'⟩
    have hm_mod : m % 3 = 1 := by
      have : (q ^ w * m) % 3 = 1 := by rw [hsm]; exact hs1mod
      rw [Nat.mul_mod, Nat.pow_mod, hq3] at this
      simpa using this
    have hm_one : m = 1 := by
      by_contra hm1
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hsm
        exact hs1pos.ne' hsm.symm
      have hms : m ∣ a ^ 2 + a + 1 := Dvd.intro_left (q ^ w) hsm
      have hle := sq_le_of_mod_three (B := a + 1) (fun t ht htm => by
        have hts1 : t ∣ a ^ 2 + a + 1 := dvd_trans htm hms
        have htpf := hmemN t ht (dvd_trans hts1 hs1N)
        have htq : t ≠ q := fun h' => hqm (by rw [← h']; exact htm)
        have hta : t ≠ a := fun h' => hand (h' ▸ hts1)
        have := ha_le t htpf htq
        exact ⟨hmod t htpf htq, by omega⟩) hm_mod (by omega)
      have := Nat.le_of_dvd hs1pos hms
      nlinarith
    rw [hm_one, mul_one] at hsm
    have hw : w ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hsm
      nlinarith
    have hqle : q ≤ a ^ 2 + a + 1 := hsm ▸ Nat.le_self_pow hw q
    have hha : a * a ≤ h := sq_le_of_mod_three (B := a) (fun t ht hth =>
      ⟨hmod t (hqh t ht hth).1 (hqh t ht hth).2, ha_le t (hqh t ht hth).1 (hqh t ht hth).2⟩)
      hh3 hh1
    nlinarith

end MetaMathlibExt
