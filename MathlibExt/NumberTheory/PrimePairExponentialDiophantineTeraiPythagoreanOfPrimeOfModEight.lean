/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Multiplicity

/-!
# Terai's conjecture for a prime hypotenuse and an odd leg congruent to 3 or 5 modulo 8

Proves uniqueness of positive solutions to `x ^ 2 + b ^ y = c ^ z` for a primitive
Pythagorean triple with `c` prime and `b % 8 = 3 ∨ b % 8 = 5`. Quadratic reciprocity forces
both exponents to be even. Coprime factorization and lifting the exponent then force them
both to be two.

Source: Jing Zhang and Yuan Li, *On the Equation
(-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024),
Article A64, Lemma 6 and Conjecture 1.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem triple_data {a b c : ℕ} (habc : a ^ 2 + b ^ 2 = c ^ 2)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) (hb : b % 8 = 3 ∨ b % 8 = 5)
    (hc : c.Prime) :
    0 < a ∧ 0 < b ∧ b < c ∧ PythagoreanTriple (b : ℤ) a c ∧ Int.gcd (b : ℤ) a = 1 := by
  have hbpos : 0 < b := by omega
  have hapos : 0 < a := by
    by_contra ha
    have ha0 : a = 0 := by omega
    have hbc : b = c := Nat.pow_left_injective (by decide : 2 ≠ 0)
      (by simpa [ha0] using habc)
    subst a
    subst b
    simp only [Nat.gcd_zero_left, Nat.gcd_self] at hgcd
    exact hc.ne_one hgcd
  have ht : PythagoreanTriple (b : ℤ) a c := by
    unfold PythagoreanTriple
    exact_mod_cast (by nlinarith [habc] : b * b + a * a = c * c)
  have hdvd : Nat.gcd a b ∣ c := by
    have h := ht.symm.gcd_dvd
    exact_mod_cast h
  have hcop : Int.gcd (b : ℤ) a = 1 := by
    norm_cast
    rw [Nat.gcd_comm]
    simpa [Nat.gcd_eq_left hdvd] using hgcd
  exact ⟨hapos, hbpos, by nlinarith, ht, hcop⟩

private theorem hypotenuse_mod_eight {a b c : ℕ} (habc : a ^ 2 + b ^ 2 = c ^ 2)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) (hb : b % 8 = 3 ∨ b % 8 = 5)
    (hc : c.Prime) : c % 8 = 5 := by
  obtain ⟨_, _, _, ht, hcop⟩ := triple_data habc hgcd hb hc
  have hbodd : (b : ℤ) % 2 = 1 := by omega
  obtain ⟨m, n, hbm, ham, hcm, _, _, _⟩ :=
    ht.coprime_classification' hcop hbodd (by exact_mod_cast hc.pos)
  have hbm8 := congrArg (Int.cast : ℤ → ZMod 8) hbm
  have hcm8 := congrArg (Int.cast : ℤ → ZMod 8) hcm
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_pow] at hbm8 hcm8
  have hb8 : (b : ZMod 8) = 3 ∨ (b : ZMod 8) = 5 := by
    rcases hb with hb | hb
    · left
      exact (ZMod.natCast_eq_natCast_iff' b 3 8).mpr (by omega)
    · right
      exact (ZMod.natCast_eq_natCast_iff' b 5 8).mpr (by omega)
  have residues : ∀ m n : ZMod 8,
      m ^ 2 - n ^ 2 = 3 ∨ m ^ 2 - n ^ 2 = 5 → m ^ 2 + n ^ 2 = 5 := by decide
  have hc8 : (c : ZMod 8) = 5 := hcm8.trans (residues m n (hbm8 ▸ hb8))
  exact (ZMod.natCast_eq_natCast_iff' c 5 8).mp hc8

private theorem leg_jacobi {a b c : ℕ} (habc : a ^ 2 + b ^ 2 = c ^ 2)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) (hb : b % 8 = 3 ∨ b % 8 = 5)
    (hc : c.Prime) : jacobiSym b c = -1 ∧ jacobiSym c b = -1 := by
  obtain ⟨_, hbpos, hbc, ht, hcop⟩ := triple_data habc hgcd hb hc
  have hc8 := hypotenuse_mod_eight habc hgcd hb hc
  have hcodd : Odd c := Nat.odd_iff.mpr (by omega)
  have hbodd : Odd b := Nat.odd_iff.mpr (by omega)
  obtain ⟨m, n, hbm, _, hcm, _, _, _⟩ :=
    ht.coprime_classification' hcop (by omega) (by exact_mod_cast hc.pos)
  have hbcop : Nat.Coprime b c :=
    (hc.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hbpos hbc)).symm
  have hne : jacobiSym b c ≠ 0 := jacobiSym.ne_zero (by exact_mod_cast hbcop)
  have hneg : jacobiSym (-2) c = -1 := by
    rw [jacobiSym.at_neg_two hcodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [hc8, show c % 2 = 1 by omega]
  have hmod : (b : ℤ) % c = (-2 * n ^ 2) % c := by
    have hbr : (b : ℤ) = (c : ℤ) + (-2 * n ^ 2) := by linarith
    rw [hbr, Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
  have hsym : jacobiSym b c = -(jacobiSym n c) ^ 2 := by
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.pow_left, hneg]
    ring
  have hvalue : jacobiSym b c = -1 := by
    rcases jacobiSym.trichotomy n c with h | h | h <;> simp [h] at hsym <;> omega
  refine ⟨hvalue, ?_⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : c % 4 = 1) hbodd]
  exact hvalue

private theorem solution_exponents_even {b c x y z : ℕ} (hy : 0 < y) (hz : 0 < z)
    (hc8 : c % 8 = 5) (hj : jacobiSym b c = -1 ∧ jacobiSym c b = -1)
    (h : x ^ 2 + b ^ y = c ^ z) : Even y ∧ Even z := by
  have heq : (x : ℤ) ^ 2 + (b : ℤ) ^ y = (c : ℤ) ^ z := by exact_mod_cast h
  have hneg : jacobiSym (-1) c = 1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four (by omega)]
  constructor
  · refine (Nat.even_or_odd y).resolve_right fun hyodd => ?_
    have hmod : (b : ℤ) ^ y % c = (-(x : ℤ) ^ 2) % c := by
      have hby : (b : ℤ) ^ y = (c : ℤ) ^ z - (x : ℤ) ^ 2 := by linarith
      have hcz : (c : ℤ) ^ z % c = 0 := Int.emod_eq_zero_of_dvd (dvd_pow_self _ hz.ne')
      rw [hby, Int.sub_emod, hcz]
      simpa only [zero_sub, Int.zero_emod] using (Int.sub_emod 0 ((x : ℤ) ^ 2) c).symm
    have hsym := jacobiSym.mod_left' hmod
    have hminus : -(x : ℤ) ^ 2 = (-1) * (x : ℤ) ^ 2 := by ring
    rw [hminus, jacobiSym.pow_left, hj.1, hyodd.neg_one_pow,
      jacobiSym.mul_left, hneg, one_mul, jacobiSym.pow_left] at hsym
    nlinarith [sq_nonneg (jacobiSym x c)]
  · refine (Nat.even_or_odd z).resolve_right fun hzodd => ?_
    have hmod : (c : ℤ) ^ z % b = (x : ℤ) ^ 2 % b := by
      have hby : (b : ℤ) ^ y % b = 0 := Int.emod_eq_zero_of_dvd (dvd_pow_self _ hy.ne')
      rw [← heq, Int.add_emod, hby, add_zero, Int.emod_emod]
    have hsym := jacobiSym.mod_left' hmod
    rw [jacobiSym.pow_left, hj.2, hzodd.neg_one_pow, jacobiSym.pow_left] at hsym
    nlinarith [sq_nonneg (jacobiSym x b)]

private theorem solution_factorization {b c x k l : ℕ} (hbpos : 0 < b)
    (hb2 : b % 2 = 1) (hc2 : c % 2 = 1) (hc : c.Prime) (hbc : Nat.Coprime b c)
    (hk : 0 < k) (hl : 0 < l) (h : x ^ 2 + (b ^ k) ^ 2 = (c ^ l) ^ 2) :
    ∃ u v : ℕ, u * v = b ∧ 0 < u ∧ 0 < v ∧
      2 * c ^ l = u ^ (2 * k) + v ^ (2 * k) := by
  have hxC : x < c ^ l := by
    by_contra hxC
    have hle := Nat.pow_le_pow_left (by omega : c ^ l ≤ x) 2
    have hp := pow_pos (pow_pos hbpos k) 2
    omega
  have hcx : Nat.Coprime (c ^ l) x := by
    apply Nat.Coprime.pow_left
    apply hc.coprime_iff_not_dvd.mpr
    intro hcx
    have hxc : c ∣ x ^ 2 := hcx.trans (dvd_pow_self x (by decide))
    have hcc : c ∣ (c ^ l) ^ 2 :=
      (dvd_pow_self c hl.ne').trans (dvd_pow_self _ (by decide))
    have hbb : c ∣ (b ^ k) ^ 2 := (Nat.dvd_add_iff_right hxc).mpr (h ▸ hcc)
    exact (hc.coprime_iff_not_dvd.mp hbc.symm)
      (hc.dvd_of_dvd_pow (hc.dvd_of_dvd_pow hbb))
  have hx2 : x % 2 = 0 := by
    have hbm : (b : ZMod 2) = 1 :=
      (ZMod.natCast_eq_natCast_iff' b 1 2).mpr (by omega)
    have hcm : (c : ZMod 2) = 1 :=
      (ZMod.natCast_eq_natCast_iff' c 1 2).mpr (by omega)
    have hm : (x : ZMod 2) ^ 2 + 1 = 1 := by
      simpa only [Nat.cast_add, Nat.cast_pow, hbm, hcm, one_pow] using
        congrArg (Nat.cast : ℕ → ZMod 2) h
    have hx0 : (x : ZMod 2) = 0 :=
      (by decide : ∀ a : ZMod 2, a ^ 2 + 1 = 1 → a = 0) x hm
    exact (ZMod.natCast_eq_natCast_iff' x 0 2).mp hx0
  have hC2 : c ^ l % 2 = 1 := by simp [Nat.pow_mod, hc2]
  have hfactors : Nat.Coprime (c ^ l - x) (c ^ l + x) := by
    let d := Nat.gcd (c ^ l - x) (c ^ l + x)
    have hdleft : d ∣ c ^ l - x := Nat.gcd_dvd_left _ _
    have hdright : d ∣ c ^ l + x := Nat.gcd_dvd_right _ _
    have hdC : d ∣ 2 * c ^ l := by
      have hs : (c ^ l - x) + (c ^ l + x) = 2 * c ^ l := by omega
      exact hs ▸ Nat.dvd_add hdleft hdright
    have hdx : d ∣ 2 * x := by
      have hs : (c ^ l + x) - (c ^ l - x) = 2 * x := by omega
      exact hs ▸ Nat.dvd_sub hdright hdleft
    have hd2 : d ∣ 2 := by
      simpa [Nat.gcd_mul_left, hcx.gcd_eq_one] using Nat.dvd_gcd hdC hdx
    have hd1 : d = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with hd | hd
      · exact hd
      · have heven : (c ^ l - x) % 2 = 0 := Nat.mod_eq_zero_of_dvd (hd ▸ hdleft)
        omega
    exact hd1
  have hprod : (c ^ l - x) * (c ^ l + x) = b ^ (2 * k) := by
    rw [mul_comm 2 k, pow_mul]
    nlinarith [Nat.sub_add_cancel hxC.le]
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (c ^ l - x) (c ^ l + x)) by
      change IsUnit (Nat.gcd (c ^ l - x) (c ^ l + x))
      rw [hfactors.gcd_eq_one]
      exact isUnit_one) hprod
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (c ^ l + x) (c ^ l - x)) by
      change IsUnit (Nat.gcd (c ^ l + x) (c ^ l - x))
      rw [hfactors.symm.gcd_eq_one]
      exact isUnit_one) (by rw [mul_comm]; exact hprod)
  have huv : u * v = b := Nat.pow_left_injective (by omega : 2 * k ≠ 0) (by
    change (u * v) ^ (2 * k) = b ^ (2 * k)
    rw [mul_pow, ← hu, ← hv, hprod])
  refine ⟨u, v, huv, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith [Nat.sub_add_cancel hxC.le]

private theorem factor_exponent_odd {b c k l u v : ℕ} (hc : c.Prime)
    (hc8 : c % 8 = 5) (hbc : Nat.Coprime b c) (huv : u * v = b) (hl : 0 < l)
    (h : 2 * c ^ l = u ^ (2 * k) + v ^ (2 * k)) : Odd k := by
  have := Fact.mk hc
  have hb0 : (b : ZMod c) ≠ 0 := by
    intro hb0
    exact (hc.coprime_iff_not_dvd.mp hbc.symm) ((ZMod.natCast_eq_zero_iff b c).mp hb0)
  have huv0 : (u : ZMod c) * v ≠ 0 := by
    simpa only [← Nat.cast_mul, huv] using hb0
  have hu0 := left_ne_zero_of_mul huv0
  have hv0 := right_ne_zero_of_mul huv0
  refine (Nat.even_or_odd k).resolve_left fun hk => ?_
  obtain ⟨t, ht⟩ := hk
  have hku : u ^ (2 * k) = (u ^ t) ^ 4 := by rw [← pow_mul, ht]; congr 1; omega
  have hkv : v ^ (2 * k) = (v ^ t) ^ 4 := by rw [← pow_mul, ht]; congr 1; omega
  have hmod := congrArg (Nat.cast : ℕ → ZMod c) h
  rw [hku, hkv] at hmod
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
    ZMod.natCast_self, zero_pow hl.ne', mul_zero] at hmod
  have hquart : ((u : ZMod c) ^ t) ^ 4 + ((v : ZMod c) ^ t) ^ 4 = 0 := hmod.symm
  have hw : (((u : ZMod c) ^ t) ^ 2 + ((v : ZMod c) ^ t) ^ 2) ^ 2 =
      2 * ((u : ZMod c) ^ t * (v : ZMod c) ^ t) ^ 2 := by
    calc _ = ((u : ZMod c) ^ t) ^ 4 + ((v : ZMod c) ^ t) ^ 4 +
          2 * ((u : ZMod c) ^ t * (v : ZMod c) ^ t) ^ 2 := by ring
      _ = _ := by rw [hquart, zero_add]
  have hs : IsSquare (2 : ZMod c) := by
    refine ⟨(((u : ZMod c) ^ t) ^ 2 + ((v : ZMod c) ^ t) ^ 2) /
      ((u : ZMod c) ^ t * (v : ZMod c) ^ t), ?_⟩
    rw [← sq, div_pow, hw,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero t hu0) (pow_ne_zero t hv0)))]
  have := (ZMod.exists_sq_eq_two_iff (by omega : c ≠ 2)).mp hs
  omega

private theorem factor_exponents_eq_one {b c k l u v : ℕ} (hb3 : 3 ≤ b)
    (hb2 : b % 2 = 1) (hbc_lt : b < c) (hc : c.Prime) (hc8 : c % 8 = 5)
    (hbc : Nat.Coprime b c) (hk : 0 < k) (hl : 0 < l) (huv : u * v = b)
    (hu : 0 < u) (hv : 0 < v)
    (h : 2 * c ^ l = u ^ (2 * k) + v ^ (2 * k)) : k = 1 ∧ l = 1 := by
  have := Fact.mk hc
  have hkodd := factor_exponent_odd hc hc8 hbc huv hl h
  have hcodd : Odd c := Nat.odd_iff.mpr (by omega)
  have hbodd : Odd b := Nat.odd_iff.mpr hb2
  have huvodd : Odd (u * v) := huv.symm ▸ hbodd
  have huodd : Odd u := (Nat.odd_mul.mp huvodd).1
  have hvodd : Odd v := (Nat.odd_mul.mp huvodd).2
  let d := (u ^ 2 + v ^ 2) / 2
  have hd : 2 * d = u ^ 2 + v ^ 2 := Nat.mul_div_cancel'
    ((show Odd (u ^ 2) from huodd.pow).add_odd (show Odd (v ^ 2) from hvodd.pow)).two_dvd
  have hdiv : u ^ 2 + v ^ 2 ∣ u ^ (2 * k) + v ^ (2 * k) := by
    simpa only [pow_mul] using hkodd.nat_add_dvd_pow_add_pow (u ^ 2) (v ^ 2)
  have hdc : d ∣ c ^ l := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hd, h]
    exact hdiv
  have hdlt : d < c ^ 2 := by
    have hui : (1 : ℤ) ≤ (u : ℤ) ^ 2 := by nlinarith
    have hvi : (1 : ℤ) ≤ (v : ℤ) ^ 2 := by nlinarith
    have hprod : (u : ℤ) ^ 2 * (v : ℤ) ^ 2 = (b : ℤ) ^ 2 := by
      rw [← mul_pow]
      exact_mod_cast congrArg (fun n : ℕ => n ^ 2) huv
    have hboundi : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hui) (sub_nonneg.mpr hvi)]
    have hbound : u ^ 2 + v ^ 2 ≤ b ^ 2 + 1 := by exact_mod_cast hboundi
    have hbsq := Nat.pow_lt_pow_left hbc_lt (by decide : 2 ≠ 0)
    have hcpos := hc.two_le
    nlinarith
  have hdpos : 1 < d := by
    by_contra hdpos
    have hu1 : u ≤ 1 := by nlinarith
    have hv1 : v ≤ 1 := by nlinarith
    have hmul := Nat.mul_le_mul hu1 hv1
    omega
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hc).mp hdc
  have hjpos : 0 < j := by
    by_contra hjpos
    have hj0 : j = 0 := by omega
    simp [hj0] at hj
    omega
  have hjlt : j < 2 := (Nat.pow_lt_pow_iff_right hc.one_lt).mp (hj ▸ hdlt)
  have hj1 : j = 1 := by omega
  have hcuv : 2 * c = u ^ 2 + v ^ 2 := by simpa only [hj, hj1, pow_one] using hd
  have hpower := add_pow_le (Nat.zero_le (u ^ 2)) (Nat.zero_le (v ^ 2)) k
  rw [← hcuv, mul_pow] at hpower
  simp only [← pow_mul] at hpower
  rw [← h, ← mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega] at hpower
  have hkl : k ≤ l := (Nat.pow_le_pow_iff_right hc.one_lt).mp
    ((mul_le_mul_iff_right₀ (pow_pos (by decide : 0 < 2) k)).mp hpower)
  have hcnot2 : ¬c ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hcnotu : ¬c ∣ u ^ 2 := by
    intro hcu
    have hcu' : c ∣ u := hc.dvd_of_dvd_pow hcu
    have hcb : c ∣ b := huv ▸ dvd_mul_of_dvd_left hcu' v
    exact (hc.coprime_iff_not_dvd.mp hbc.symm) hcb
  have hval := Nat.multiplicity_pow_add_pow hcodd
    (show c ∣ u ^ 2 + v ^ 2 by rw [← hcuv]; exact dvd_mul_left c 2) hcnotu hkodd
  simp only [← pow_mul, ← h, ← hcuv] at hval
  rw [Nat.multiplicity_mul (by decide) (pow_ne_zero l hc.ne_zero),
    Nat.multiplicity_mul (by decide) hc.ne_zero,
    multiplicity_eq_zero_of_not_dvd hcnot2,
    Nat.multiplicity_prime_pow, Nat.Prime.multiplicity_self, zero_add, zero_add] at hval
  have hbound := mul_multiplicity_le (p := c) (n := k)
  have hk1 : k = 1 := by
    by_contra hk1
    have hk2 : 2 ≤ k := by omega
    have hmpos : 0 < multiplicity c k := by omega
    have hc5 : 5 ≤ c := by omega
    nlinarith
  refine ⟨hk1, ?_⟩
  simpa [hk1] using hval


/-- **Terai's conjecture when $c$ is prime and $b \equiv \pm 5 \pmod 8$.** Let $a, b, c$ be
natural numbers with $a^2 + b^2 = c^2$, $\gcd(a, b, c) = 1$, $b \equiv \pm 5 \pmod 8$ (that is,
$b$ is $3$ or $5$ modulo $8$) and $c$ prime. Then for all positive integers $x, y, z$, the
equation $x^2 + b^y = c^z$ holds if and only if $(x, y, z) = (a, 2, 2)$.

This case of the conjecture is due to Yuan and Wang. Terai's conjecture (the paper's Conjecture 1)
also assumes $a$ even, which follows here since $b$ is odd.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Lemma 6 and Conjecture 1. -/
public theorem terai_pythagorean_of_prime_of_mod_eight {a b c : ℕ} (habc : a ^ 2 + b ^ 2 = c ^ 2)
    (hgcd : Nat.gcd (Nat.gcd a b) c = 1) (hb : b % 8 = 3 ∨ b % 8 = 5) (hc : c.Prime)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + b ^ y = c ^ z ↔ (x, y, z) = (a, 2, 2)
    := by
  constructor
  · intro h
    obtain ⟨_, hbpos, hbc_lt, _, _⟩ := triple_data habc hgcd hb hc
    have hc8 := hypotenuse_mod_eight habc hgcd hb hc
    have hbc : Nat.Coprime b c :=
      (hc.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hbpos hbc_lt)).symm
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := solution_exponents_even hy hz hc8
      (leg_jacobi habc hgcd hb hc) h
    have hkpos : 0 < k := by omega
    have hlpos : 0 < l := by omega
    rw [hk, hl, show k + k = k * 2 by omega, show l + l = l * 2 by omega,
      pow_mul, pow_mul] at h
    obtain ⟨u, v, huv, hu, hv, hsum⟩ := solution_factorization hbpos (by omega) (by omega)
      hc hbc hkpos hlpos h
    obtain ⟨hk1, hl1⟩ := factor_exponents_eq_one (by omega) (by omega) hbc_lt hc hc8
      hbc hkpos hlpos huv hu hv hsum
    rw [hk1, hl1, pow_one, pow_one] at h
    have hxa : x = a := by nlinarith [hx]
    simp only [Prod.mk.injEq]
    exact ⟨hxa, by omega, by omega⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact habc

end

end MetaMathlibExt
