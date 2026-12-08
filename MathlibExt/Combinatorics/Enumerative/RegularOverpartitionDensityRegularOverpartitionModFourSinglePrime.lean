/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularOverpartition
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DivisorCountParity

/-!
# ℓ-regular overpartitions along powers of one prime

For natural numbers `ℓ p k n j`, with `ℓ ≡ 3 (mod 4)`, `p` prime, `p > 2`,
`p ≢ 1 (mod 6)`, and `j ≢ 0 (mod p)`, the theorem proves that `regularOverpartitionCount`
vanishes modulo four at `p ^ (2 * k + 2) * (4 * n + 1) + p ^ (2 * k + 1) * (4 * j)`.
The proof uses the truncated generating product and parity of allowed divisor counts.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Corollary 1.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset Polynomial

private noncomputable def factor (a N : ℕ) : Polynomial (ZMod 4) :=
  (1 + X ^ a) * ∑ i ∈ range (N + 1), X ^ (a * i)

private theorem geom_coeff (a N t : ℕ) (ha : 0 < a) (ht : t ≤ N) :
    (∑ i ∈ range (N + 1), (X ^ (a * i) : Polynomial (ZMod 4))).coeff t =
      if a ∣ t then 1 else 0 := by
  rw [finsetSum_coeff]
  by_cases hd : a ∣ t
  · rw [ite_eq_left hd]
    have he : a * (t / a) = t := Nat.mul_div_cancel' hd
    rw [sum_eq_single (t / a)]
    · simp [coeff_X_pow, he]
    · intro b hb hne
      have hbt : t ≠ a * b := by
        intro h
        apply hne
        exact Nat.eq_of_mul_eq_mul_left ha (h.symm.trans he.symm)
      simp [coeff_X_pow, hbt]
    · intro hn
      exact (hn (mem_range.mpr (by have := Nat.div_le_self t a; omega))).elim
  · rw [ite_eq_right hd]
    apply sum_eq_zero
    intro b hb
    have hbt : t ≠ a * b := fun h => hd ⟨b, h⟩
    simp [coeff_X_pow, hbt]

private theorem factor_coeff (a N t : ℕ) (ha : 0 < a) (ht : t ≤ N) :
    (factor a N).coeff t = if t = 0 then 1 else if a ∣ t then 2 else 0 := by
  rw [factor, add_mul, one_mul, coeff_add, coeff_X_pow_mul', geom_coeff a N t ha ht]
  by_cases hat : a ≤ t
  · rw [ite_eq_left hat, geom_coeff a N (t - a) ha (by omega)]
    have h0 : t ≠ 0 := by omega
    have hd : a ∣ t - a ↔ a ∣ t := Nat.dvd_sub_iff_left hat (dvd_refl a)
    simp [h0, hd]
    split_ifs <;> norm_num
  · rw [ite_eq_right hat]
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hd : ¬ a ∣ t := fun h => hat (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h)
      simp [ht0, hd]

private theorem product_coeff (s : Finset ℕ) (N t : ℕ)
    (hs : ∀ a ∈ s, 0 < a) (ht : t ≤ N) :
    (∏ a ∈ s, factor a N).coeff t =
      if t = 0 then 1 else 2 * ((s.filter (· ∣ t)).card : ZMod 4) := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have hap : 0 < a := hs a (mem_insert_self a s)
    have hsp : ∀ b ∈ s, 0 < b := fun b hb => hs b (mem_insert_of_mem hb)
    rw [prod_insert ha]
    by_cases ht0 : t = 0
    · subst t
      rw [mul_coeff_zero, factor_coeff a N 0 hap (by omega), ih 0 hsp (by omega)]
      simp
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      have hsum :
          (∑ ij ∈ antidiagonal r,
            (factor a N).coeff (ij.1 + 1) * (∏ b ∈ s, factor b N).coeff ij.2) =
          (factor a N).coeff (r + 1) := by
        rw [sum_eq_single (r, 0)]
        · rw [ih 0 hsp (by omega)]
          simp
        · intro ij hij hne
          have he := mem_antidiagonal.mp hij
          have hy : ij.2 ≠ 0 := by
            intro h
            apply hne
            apply Prod.ext <;> simp_all
          rw [factor_coeff a N (ij.1 + 1) hap (by omega), ih ij.2 hsp (by omega)]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, hy]
          split_ifs
          · calc
              _ = (4 : ZMod 4) * ((s.filter (· ∣ ij.2)).card : ZMod 4) := by ring
              _ = 0 := by rw [show (4 : ZMod 4) = 0 from by decide, zero_mul]
          · simp
        · simp
      rw [hsum, factor_coeff a N 0 hap (by omega), ih (r + 1) hsp ht,
        factor_coeff a N (r + 1) hap ht]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, one_mul,
        filter_insert]
      by_cases hd : a ∣ r + 1
      · simp [hd, card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
        ring
      · simp [hd]

private theorem nonsquare_prime_power (p k q : ℕ) (hp : p.Prime)
    (hq : ¬ p ∣ q) : ¬ IsSquare (p ^ (2 * k + 1) * q) := by
  intro hsq
  have hq0 : q ≠ 0 := fun h => hq (h ▸ dvd_zero p)
  have he := (Nat.isSquare_iff_even_factorization.mp hsq) p hp
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq0,
    Finsupp.add_apply, hp.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hq, add_zero] at he
  obtain ⟨r, hr⟩ := he
  omega

private theorem excluded_card (ℓ q : ℕ) (hℓ : 0 < ℓ) (hq : q ≠ 0) :
    ((ℓ * q).divisors.filter (ℓ ∣ ·)).card = q.divisors.card := by
  symm
  apply Finset.card_bij (fun a _ => ℓ * a)
  · intro a ha
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left ℓ (Nat.dvd_of_mem_divisors ha), mul_ne_zero hℓ.ne' hq⟩,
      dvd_mul_right ℓ a⟩
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hℓ hab
  · intro b hb
    obtain ⟨hb, hd⟩ := mem_filter.mp hb
    obtain ⟨a, rfl⟩ := hd
    exact ⟨a, Nat.mem_divisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hℓ).mp (Nat.dvd_of_mem_divisors hb), hq⟩, rfl⟩

private theorem allowed_even (ℓ m : ℕ) (hℓ : Nat.ModEq 4 ℓ 3)
    (hm : Nat.ModEq 4 m 1) (hsq : ¬ IsSquare m) :
    Even (m.divisors.filter (fun a => ¬ ℓ ∣ a)).card := by
  have hall := Nat.even_card_divisors_of_not_isSquare hsq
  by_cases hd : ℓ ∣ m
  · obtain ⟨q, rfl⟩ := hd
    have hlpos : 0 < ℓ := by have h := hℓ; change ℓ % 4 = 3 % 4 at h; omega
    have hq0 : q ≠ 0 := by intro h; apply hsq; simp [h, IsSquare]
    have hqsq : ¬ IsSquare q := by
      rintro ⟨z, rfl⟩
      have hmod : (ℓ * (z * z)) % 4 = 1 := hm
      rw [Nat.mul_mod ℓ (z * z), Nat.mul_mod z z, hℓ] at hmod
      have hz := Nat.mod_lt z (by decide : 0 < 4)
      generalize z % 4 = r at hmod hz
      interval_cases r <;> norm_num at hmod
    have hexc := Nat.even_card_divisors_of_not_isSquare hqsq
    rw [← excluded_card ℓ q hlpos hq0] at hexc
    have hcard := Finset.card_filter_add_card_filter_not (s := (ℓ * q).divisors) (ℓ ∣ ·)
    obtain ⟨a, ha⟩ := hall
    obtain ⟨b, hb⟩ := hexc
    exact ⟨a - b, by omega⟩
  · have hf : m.divisors.filter (fun a => ¬ ℓ ∣ a) = m.divisors :=
      Finset.filter_true_of_mem fun a ha h => hd (h.trans (Nat.dvd_of_mem_divisors ha))
    rwa [hf]

/--
**$\ell$-regular overpartitions vanish modulo $4$ along powers of one prime.** For a natural
number $\ell$, let $A_\ell(m)$ be the number of overpartitions of $m$ with no part divisible by
$\ell$. Let $\ell \equiv 3 \pmod 4$, and let $p > 2$ be a prime with $p \not\equiv 1 \pmod 6$.
Then for all natural numbers $k$, $n$ and $j$ with $j \not\equiv 0 \pmod p$,
$$A_\ell\big(p^{2k+2}(4n + 1) + 4j \, p^{2k+1}\big) \equiv 0 \pmod 4.$$

The condition modulo $6$ is the one printed in the paper; it is not replaced by the condition
$p \equiv 3 \pmod 4$ of Theorem 5.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Corollary 1.
-/
public theorem regularOverpartition_mod_four_single_prime
    (ℓ p k n j : ℕ) (hℓ : Nat.ModEq 4 ℓ 3)
    (hp : p.Prime) (hp2 : 2 < p) (hp6 : ¬ Nat.ModEq 6 p 1)
    (hj : ¬ Nat.ModEq p j 0) :
    Nat.ModEq 4
      (regularOverpartitionCount ℓ
        (p ^ (2 * k + 2) * (4 * n + 1) +
          p ^ (2 * k + 1) * (4 * j)))
      0
    := by
  let m := p ^ (2 * k + 2) * (4 * n + 1) + p ^ (2 * k + 1) * (4 * j)
  have hm : m = p ^ (2 * k + 1) * (p * (4 * n + 1) + 4 * j) := by
    dsimp [m]
    rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega, pow_succ]
    ring
  have hp4 : ¬ p ∣ 4 := by
    intro h
    have hd : p ∣ 2 := (hp.dvd_mul.mp (show p ∣ 2 * 2 from h)).elim id id
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · subst p
      exact hp6 (Nat.ModEq.refl 1)
    · omega
  have hq : ¬ p ∣ p * (4 * n + 1) + 4 * j := by
    intro h
    have hd : p ∣ 4 * j := (Nat.dvd_add_right (dvd_mul_right p (4 * n + 1))).mp h
    have hjd := (hp.dvd_mul.mp hd).resolve_left hp4
    exact hj (Nat.modEq_zero_iff_dvd.mpr hjd)
  have hsq : ¬ IsSquare m := hm ▸ nonsquare_prime_power p k _ hp hq
  have hm0 : m ≠ 0 := by intro h; apply hsq; simp [h, IsSquare]
  have hpodd := hp.odd_of_ne_two (by omega)
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    rw [Nat.odd_iff] at hpodd
    omega
  have hm1 : Nat.ModEq 4 m 1 := by
    have hpow : p ^ (2 * k + 2) % 4 = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, Nat.pow_mod]
      have hp_sq : (p ^ 2) % 4 = 1 := by
        rw [pow_two, Nat.mul_mod]
        rcases hpmod with h | h <;> rw [h]
      rw [hp_sq, one_pow]
      decide
    change m % 4 = 1
    dsimp [m]
    rw [Nat.add_mod, Nat.mul_mod, hpow]
    have hn : (4 * n + 1) % 4 = 1 := by omega
    have hj4 : (p ^ (2 * k + 1) * (4 * j)) % 4 = 0 := by
      rw [Nat.mul_mod, Nat.mul_mod 4 j]
      simp
    rw [hn, hj4]
  have hev := allowed_even ℓ m hℓ hm1 hsq
  have hlpos : 1 ≤ ℓ := by change ℓ % 4 = 3 % 4 at hℓ; omega
  rw [← regularOverpartitionCount_eq_coeff_truncatedProduct ℓ m m hlpos le_rfl]
  rw [Nat.modEq_zero_iff_dvd]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  let P : Polynomial ℕ := ∏ a ∈ (Icc 1 m).filter (fun a => ¬ ℓ ∣ a),
    (1 + X ^ a) * ∑ i ∈ range (m + 1), X ^ (a * i)
  change (Nat.castRingHom (ZMod 4)) (P.coeff m) = 0
  rw [← Polynomial.coeff_map (Nat.castRingHom (ZMod 4))]
  dsimp only [P]
  simp only [Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  change (∏ a ∈ (Icc 1 m).filter (fun a => ¬ ℓ ∣ a), factor a m).coeff m = 0
  rw [product_coeff _ m m (fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).1) le_rfl,
    ite_eq_right hm0]
  have hf : (((Icc 1 m).filter (fun a => ¬ ℓ ∣ a)).filter (· ∣ m)) =
      m.divisors.filter (fun a => ¬ ℓ ∣ a) := by
    ext a
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨ha, hla⟩, had⟩
      exact ⟨⟨had, hm0⟩, hla⟩
    · rintro ⟨⟨had, _⟩, hla⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hm0),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) had⟩, hla⟩, had⟩
  rw [hf]
  obtain ⟨c, hc⟩ := hev
  rw [hc, Nat.cast_add]
  calc
    _ = (4 : ZMod 4) * c := by ring
    _ = 0 := by rw [show (4 : ZMod 4) = 0 from by decide, zero_mul]

end

end MetaMathlibExt
