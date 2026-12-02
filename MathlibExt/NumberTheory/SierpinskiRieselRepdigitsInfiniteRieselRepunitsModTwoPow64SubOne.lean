/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.RieselRepdigit101
public import MathlibExt.NumberTheory.SierpinskiRepinteger18107
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Infinitely many Riesel repunits from primitive prime divisors

Fix `τ` and primitive prime divisors `p j` of `2 ^ (2 ^ j) - 1` for `1 ≤ j ≤ τ`, and a
primitive prime divisor `q ≠ p τ` of `2 ^ (2 ^ τ) - 1`. If `b > 2` is `1` modulo the
product of the `p j`, and `b` is `0` or `1` modulo `q` or has multiplicative order modulo
`q` coprime to that product (with `b` neither `0` nor `1` modulo `q`), then infinitely many
positive-length `b`-repunits are Riesel numbers. The exponent is either a multiple of `2 ^ τ`,
where `q` supplies a divisor, or an odd multiple of `2 ^ (j - 1)`, where `p j` supplies a divisor.
The Chinese remainder theorem gives arbitrarily large odd lengths with the required residues.

In particular, for a base `b` congruent to `16518444216571` modulo `2 ^ 64 - 1`, there are
infinitely many Riesel numbers among the `b`-repunits `(b ^ t - 1) / (b - 1)` with `t ≥ 1`.
The primes for this case are `3`, `5`, `17`, `257`, `65537`, `641` and `6700417`.

## Main results

* `MetaMathlibExt.infinite_riesel_repunits_of_primitive_divisors`
* `MetaMathlibExt.infinite_riesel_repunits_mod_two_pow_64_sub_one`

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes,
  Leif Schaumann and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*,
  INTEGERS 26 (2026), Article A12, pp. 1–13, Section 2 (Equation (3)), Theorem 3.13
  and Corollary 3.14.
-/

namespace MetaMathlibExt

namespace infinite_riesel_repunits_mod_two_pow_64_sub_one

private theorem repunit_mul_sub {b t : ℕ} (hb2 : 2 ≤ b) :
    repstring b 1 0 t * (b - 1) = b ^ t - 1 := by
  simp only [repstring, Nat.digits_of_lt b 1 (by decide) (by omega),
    List.length_singleton, zero_add, one_mul, pow_one]
  exact Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one b t)

private theorem repunit_eq_sum {b t : ℕ} (hb2 : 2 ≤ b) :
    repstring b 1 0 t = ∑ i ∈ Finset.range t, b ^ i := by
  simp only [repstring, Nat.digits_of_lt b 1 (by decide) (by omega),
    List.length_singleton, zero_add, one_mul, pow_one]
  exact (Nat.geomSum_eq hb2 t).symm

end infinite_riesel_repunits_mod_two_pow_64_sub_one

open infinite_riesel_repunits_mod_two_pow_64_sub_one (repunit_eq_sum) in
/-- **A repunit is at least its length.** In a base $b \ge 2$, a repunit with $t$ digits has
value at least $t$. -/
public theorem repunit_ge_length {b t : ℕ} (hb2 : 2 ≤ b) :
    t ≤ repstring b 1 0 t := by
  rw [repunit_eq_sum hb2]
  calc t = ∑ i ∈ Finset.range t, 1 := by simp [Finset.sum_const, Finset.card_range]
    _ ≤ ∑ i ∈ Finset.range t, b ^ i :=
      Finset.sum_le_sum (fun i _ => Nat.one_le_pow i b (by omega))

namespace infinite_riesel_repunits_mod_two_pow_64_sub_one

private theorem modeq_of_cover {n m r : ℕ} (hcase : n % 64 % m = r) (hdiv : m ∣ 64)
    (hrm : r < m) : n ≡ r [MOD m] := by
  have h1 : n % m = n % 64 % m := (Nat.mod_mod_of_dvd n hdiv).symm
  have h2 : n % m = r % m := by rw [h1, hcase, Nat.mod_eq_of_lt hrm]
  exact h2

private theorem dvd_of_pclass {b t n p m r : ℕ} (hb2 : 2 ≤ b) (ht1 : 1 ≤ t)
    (hb1p : b ≡ 1 [MOD p]) (htmod : t % p = p - 1) (hn : n ≡ r [MOD m])
    (hrm : r < m) (hp2 : 2 ≤ p) (h2m : 2 ^ m ≡ 1 [MOD p])
    (h2r : 2 ^ r ≡ p - 1 [MOD p]) :
    p ∣ repstring b 1 0 t * 2 ^ n - 1 := by
  have hNmod : repstring b 1 0 t % p = t % p := by
    have hterm : ∀ i ∈ Finset.range t, b ^ i % p = 1 := by
      intro i _
      have hpow : b ^ i ≡ 1 [MOD p] := by simpa using hb1p.pow i
      have h : b ^ i % p = 1 % p := hpow
      rwa [Nat.mod_eq_of_lt (show (1 : ℕ) < p by omega)] at h
    rw [repunit_eq_sum hb2, Finset.sum_nat_mod, Finset.sum_congr rfl hterm]
    simp [Finset.sum_const, Finset.card_range]
  have hN : repstring b 1 0 t ≡ p - 1 [MOD p] := by
    have hmod : repstring b 1 0 t % p = (p - 1) % p := by
      rw [hNmod, htmod, Nat.mod_eq_of_lt (show p - 1 < p by omega)]
    exact hmod
  have hnm : n % m = r := by
    have h : n % m = r % m := hn
    rwa [Nat.mod_eq_of_lt hrm] at h
  have hndecomp : n = r + m * (n / m) := by
    have h := Nat.div_add_mod n m
    omega
  have h2nm : (2 : ℕ) ^ n = 2 ^ r * (2 ^ m) ^ (n / m) := by
    conv_lhs => rw [hndecomp]
    rw [pow_add, pow_mul]
  have h2n : (2 : ℕ) ^ n ≡ 2 ^ r [MOD p] := by
    rw [h2nm]
    simpa using (h2m.pow (n / m)).mul_left (2 ^ r)
  have hsq : (p - 1) * (p - 1) ≡ 1 [MOD p] := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    have e1 : k + 2 - 1 = k + 1 := by omega
    have e : (k + 2 - 1) * (k + 2 - 1) = 1 + (k + 2) * k := by rw [e1]; ring
    have hmod : ((k + 2 - 1) * (k + 2 - 1)) % (k + 2) = 1 % (k + 2) := by
      rw [e, Nat.add_mul_mod_self_left]
    exact hmod
  have hfin : repstring b 1 0 t * 2 ^ n ≡ 1 [MOD p] :=
    (hN.mul (h2n.trans h2r)).trans hsq
  have h1N : (1 : ℕ) ≤ repstring b 1 0 t * 2 ^ n := by
    have hNt : t ≤ repstring b 1 0 t := repunit_ge_length hb2
    have hN1 : (1 : ℕ) ≤ repstring b 1 0 t := by omega
    have h2n1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have hmul := Nat.mul_le_mul hN1 h2n1
    omega
  exact (Nat.modEq_iff_dvd' h1N).mp hfin.symm

private theorem dvd_of_qclass {b t n : ℕ} (hb2 : 2 ≤ b) (ht1 : 1 ≤ t)
    (htM : t % 2233472 = 1) (hn0 : n % 64 = 0)
    (hpowM : b ^ 2233472 ≡ 1 [MOD 6700417]) (hbq1 : ¬ b ≡ 1 [MOD 6700417]) :
    6700417 ∣ repstring b 1 0 t * 2 ^ n - 1 := by
  have h2q : (2 : ℕ) ^ 64 ≡ 1 [MOD 6700417] := by decide
  have hq : Nat.Prime 6700417 := by norm_num
  have htdecomp : t = 1 + 2233472 * (t / 2233472) := by
    have h := Nat.div_add_mod t 2233472
    omega
  have hbtm : b ^ t = b * (b ^ 2233472) ^ (t / 2233472) := by
    conv_lhs => rw [htdecomp]
    rw [pow_add, pow_one, pow_mul]
  have hbt : b ^ t ≡ b [MOD 6700417] := by
    rw [hbtm]
    simpa using (hpowM.pow (t / 2233472)).mul_left b
  have h1b : (1 : ℕ) ≤ b := by omega
  have h1bt : (1 : ℕ) ≤ b ^ t := Nat.one_le_pow t b (by omega)
  have hsub : b ^ t - 1 ≡ b - 1 [MOD 6700417] := hbt.sub_right h1bt h1b
  have hmul : repstring b 1 0 t * (b - 1) ≡ 1 * (b - 1) [MOD 6700417] := by
    rw [repunit_mul_sub hb2]
    simpa using hsub
  have hcop : Nat.gcd 6700417 (b - 1) = 1 :=
    (hq.coprime_iff_not_dvd).mpr
      (fun hdvd => hbq1 (((Nat.modEq_iff_dvd' h1b).mpr hdvd).symm))
  have hN1 : repstring b 1 0 t ≡ 1 [MOD 6700417] :=
    Nat.ModEq.cancel_right_of_coprime hcop hmul
  have hndecomp : n = 64 * (n / 64) := by
    have h := Nat.div_add_mod n 64
    omega
  have h2nq : (2 : ℕ) ^ n ≡ 1 [MOD 6700417] := by
    have e : (2 : ℕ) ^ n = ((2 : ℕ) ^ 64) ^ (n / 64) := by
      conv_lhs => rw [hndecomp]
      rw [pow_mul]
    rw [e]
    simpa using h2q.pow (n / 64)
  have hfin : repstring b 1 0 t * 2 ^ n ≡ 1 [MOD 6700417] :=
    (hN1.mul h2nq).trans (by decide)
  have h1N : (1 : ℕ) ≤ repstring b 1 0 t * 2 ^ n := by
    have hNt : t ≤ repstring b 1 0 t := repunit_ge_length hb2
    have hNge : (1 : ℕ) ≤ repstring b 1 0 t := by omega
    have h2n1 : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have hle := Nat.mul_le_mul hNge h2n1
    omega
  exact (Nat.modEq_iff_dvd' h1N).mp hfin.symm

private theorem pow_chain : 6692726 ^ 2233472 ≡ 1 [MOD 6700417] := by
  have h1 : 6692726 ^ 128 ≡ 3302943 [MOD 6700417] := by decide
  have h2 : 6692726 ^ 16384 ≡ 903215 [MOD 6700417] := by
    have earith : (128 : ℕ) * 128 = 16384 := by norm_num
    have e : 6692726 ^ 16384 = (6692726 ^ 128) ^ 128 := by
      rw [← earith, pow_mul]
    rw [e]
    exact (h1.pow 128).trans (by decide)
  have h3 : 6692726 ^ 2228224 ≡ 4131723 [MOD 6700417] := by
    have earith : (16384 : ℕ) * 136 = 2228224 := by norm_num
    have e : 6692726 ^ 2228224 = (6692726 ^ 16384) ^ 136 := by
      rw [← earith, pow_mul]
    rw [e]
    exact (h2.pow 136).trans (by decide)
  have h4 : 6692726 ^ 5248 ≡ 377034 [MOD 6700417] := by
    have earith : (128 : ℕ) * 41 = 5248 := by norm_num
    have e : 6692726 ^ 5248 = (6692726 ^ 128) ^ 41 := by
      rw [← earith, pow_mul]
    rw [e]
    exact (h1.pow 41).trans (by decide)
  have eM : 6692726 ^ 2233472 = 6692726 ^ 2228224 * 6692726 ^ 5248 := by
    have earith : (2228224 : ℕ) + 5248 = 2233472 := by norm_num
    rw [← earith, pow_add]
  rw [eM]
  exact (h3.mul h4).trans (by decide)

private theorem mod_two_of_modM {t : ℕ} (htM : t % 2233472 = 1) : t % 2 = 1 := by
  omega

private theorem one_le_of_modM {t : ℕ} (htM : t % 2233472 = 1) : 1 ≤ t := by
  omega

private theorem lo_of_modP {t : ℕ}
    (htP : t % 2753074036095 = 2753074036095 - 1) :
    2753074036095 - 1 ≤ t := by
  omega

private theorem mod_two_eq_zero_of_dvd {x : ℕ} (h : 2 ∣ x) : x % 2 = 0 := by
  omega

private theorem size_bound {N t n p : ℕ} (hNt : t ≤ N)
    (htlo : 2753074036095 - 1 ≤ t) (hNN : N * 2 ≤ N * 2 ^ n)
    (hp : p ≤ 6700417) : p < N * 2 ^ n - 1 := by
  omega

private theorem lt_of_eq_add_pos {a b d : ℕ} (h : b = a + d) (hpos : 1 ≤ d) :
    a < b := by
  omega

private theorem mod3_of_modP {t : ℕ}
    (htP : t % 2753074036095 = 2753074036095 - 1) : t % 3 = 2 := by
  omega

private theorem mod5_of_modP {t : ℕ}
    (htP : t % 2753074036095 = 2753074036095 - 1) : t % 5 = 4 := by
  omega

private theorem mod17_of_modP {t : ℕ}
    (htP : t % 2753074036095 = 2753074036095 - 1) : t % 17 = 16 := by
  omega

private theorem mod257_of_modP {t : ℕ}
    (htP : t % 2753074036095 = 2753074036095 - 1) : t % 257 = 256 := by
  omega

private theorem mod65537_of_modP {t : ℕ}
    (htP : t % 2753074036095 = 2753074036095 - 1) : t % 65537 = 65536 := by
  omega

private theorem mod641_of_modP {t : ℕ}
    (htP : t % 2753074036095 = 2753074036095 - 1) : t % 641 = 640 := by
  omega

private theorem isRiesel_of_residues {b t : ℕ} (hb2 : 2 ≤ b)
    (hbP : b ≡ 1 [MOD 2753074036095])
    (htP : t % 2753074036095 = 2753074036095 - 1) (htM : t % 2233472 = 1)
    (hpowM : b ^ 2233472 ≡ 1 [MOD 6700417])
    (hbq1 : ¬ b ≡ 1 [MOD 6700417]) :
    IsRieselNumber (repstring b 1 0 t) := by
  have ht1 : 1 ≤ t := one_le_of_modM htM
  have hNsum : repstring b 1 0 t = ∑ i ∈ Finset.range t, b ^ i :=
    repunit_eq_sum hb2
  have hoddN : Odd (repstring b 1 0 t) := by
    rcases Nat.even_or_odd b with heven | hodd
    · have hNmod2 : repstring b 1 0 t % 2 = 1 := by
        rw [hNsum, Finset.sum_nat_mod]
        have hterm0 : ∀ i ∈ Finset.range t, i ≠ 0 → b ^ i % 2 = 0 := by
          intro i _ hi0
          have hdvd : 2 ∣ b ^ i :=
            (even_iff_two_dvd.mp heven).trans (dvd_pow_self b hi0)
          exact mod_two_eq_zero_of_dvd hdvd
        have h0mem : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.mpr ht1
        have hsum : (∑ i ∈ Finset.range t, b ^ i % 2) = 1 := by
          rw [Finset.sum_eq_single 0 hterm0 (fun h => (h h0mem).elim)]
          rw [pow_zero]
          decide
        rw [hsum]
      exact Nat.odd_iff.mpr hNmod2
    · have ht2 : t % 2 = 1 := mod_two_of_modM htM
      have hNmod2 : repstring b 1 0 t % 2 = 1 := by
        rw [hNsum, Finset.sum_nat_mod]
        have hterm : ∀ i ∈ Finset.range t, b ^ i % 2 = 1 :=
          fun i _ => Nat.odd_iff.mp hodd.pow
        have hsum1 : (∑ i ∈ Finset.range t, (1 : ℕ)) = t := by
          simp [Finset.sum_const, Finset.card_range]
        rw [Finset.sum_congr rfl hterm, hsum1]
        exact ht2
      exact Nat.odd_iff.mpr hNmod2
  refine ⟨hoddN, ?_⟩
  intro n hn1
  have h2n : (2 : ℕ) ≤ 2 ^ n := by
    have h := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hn1
    rwa [pow_one] at h
  have hNt : t ≤ repstring b 1 0 t := repunit_ge_length hb2
  have htlo : 2753074036095 - 1 ≤ t := lo_of_modP htP
  have hNN : repstring b 1 0 t * 2 ≤ repstring b 1 0 t * 2 ^ n :=
    Nat.mul_le_mul le_rfl h2n
  have hcover : ∀ c : Fin 64, (c : ℕ) % 64 = 0 ∨ (c : ℕ) % 2 = 1 ∨
      (c : ℕ) % 4 = 2 ∨ (c : ℕ) % 8 = 4 ∨ (c : ℕ) % 16 = 8 ∨
      (c : ℕ) % 32 = 16 ∨ (c : ℕ) % 64 = 32 := by decide
  rcases hcover ⟨n % 64, Nat.mod_lt _ (by decide)⟩ with
    h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have h0' : n % 64 % 64 = 0 := h0
    have hn0 : n % 64 = 0 := by rwa [Nat.mod_mod] at h0'
    have hdvd : 6700417 ∣ repstring b 1 0 t * 2 ^ n - 1 :=
      dvd_of_qclass hb2 ht1 htM hn0 hpowM hbq1
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide)
      (size_bound hNt htlo hNN (by decide))
  · have h1' : n % 64 % 2 = 1 := h1
    have hn : n ≡ 1 [MOD 2] := modeq_of_cover h1' (by decide) (by decide)
    have htmod : t % 3 = 2 := mod3_of_modP htP
    have hb13 : b ≡ 1 [MOD 3] := hbP.of_dvd (by decide)
    have hdvd : 3 ∣ repstring b 1 0 t * 2 ^ n - 1 :=
      dvd_of_pclass hb2 ht1 hb13 htmod hn (by decide) (by decide) (by decide)
        (by decide)
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide)
      (size_bound hNt htlo hNN (by decide))
  · have h2' : n % 64 % 4 = 2 := h2
    have hn : n ≡ 2 [MOD 4] := modeq_of_cover h2' (by decide) (by decide)
    have htmod : t % 5 = 4 := mod5_of_modP htP
    have hb15 : b ≡ 1 [MOD 5] := hbP.of_dvd (by decide)
    have hdvd : 5 ∣ repstring b 1 0 t * 2 ^ n - 1 :=
      dvd_of_pclass hb2 ht1 hb15 htmod hn (by decide) (by decide) (by decide)
        (by decide)
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide)
      (size_bound hNt htlo hNN (by decide))
  · have h3' : n % 64 % 8 = 4 := h3
    have hn : n ≡ 4 [MOD 8] := modeq_of_cover h3' (by decide) (by decide)
    have htmod : t % 17 = 16 := mod17_of_modP htP
    have hb117 : b ≡ 1 [MOD 17] := hbP.of_dvd (by decide)
    have hdvd : 17 ∣ repstring b 1 0 t * 2 ^ n - 1 :=
      dvd_of_pclass hb2 ht1 hb117 htmod hn (by decide) (by decide) (by decide)
        (by decide)
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide)
      (size_bound hNt htlo hNN (by decide))
  · have h4' : n % 64 % 16 = 8 := h4
    have hn : n ≡ 8 [MOD 16] := modeq_of_cover h4' (by decide) (by decide)
    have htmod : t % 257 = 256 := mod257_of_modP htP
    have hb1257 : b ≡ 1 [MOD 257] := hbP.of_dvd (by decide)
    have hdvd : 257 ∣ repstring b 1 0 t * 2 ^ n - 1 :=
      dvd_of_pclass hb2 ht1 hb1257 htmod hn (by decide) (by decide) (by decide)
        (by decide)
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide)
      (size_bound hNt htlo hNN (by decide))
  · have h5' : n % 64 % 32 = 16 := h5
    have hn : n ≡ 16 [MOD 32] := modeq_of_cover h5' (by decide) (by decide)
    have htmod : t % 65537 = 65536 := mod65537_of_modP htP
    have hb165537 : b ≡ 1 [MOD 65537] := hbP.of_dvd (by decide)
    have hdvd : 65537 ∣ repstring b 1 0 t * 2 ^ n - 1 :=
      dvd_of_pclass hb2 ht1 hb165537 htmod hn (by decide) (by decide) (by decide)
        (by decide)
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide)
      (size_bound hNt htlo hNN (by decide))
  · have h6' : n % 64 % 64 = 32 := h6
    have hn : n ≡ 32 [MOD 64] := modeq_of_cover h6' (by decide) (by decide)
    have htmod : t % 641 = 640 := mod641_of_modP htP
    have hb1641 : b ≡ 1 [MOD 641] := hbP.of_dvd (by decide)
    have hdvd : 641 ∣ repstring b 1 0 t * 2 ^ n - 1 :=
      dvd_of_pclass hb2 ht1 hb1641 htmod hn (by decide) (by decide) (by decide)
        (by decide)
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide)
      (size_bound hNt htlo hNN (by decide))

end infinite_riesel_repunits_mod_two_pow_64_sub_one

/-- **Infinitely many Riesel repunits in bases $b \equiv 16518444216571 \pmod{2^{64} - 1}$.**
Let $b$ be a natural number with $b \equiv 16518444216571 \pmod{18446744073709551615}$, where
$18446744073709551615 = 2^{64} - 1$. Then there are infinitely many Riesel numbers among the
$b$-repunits $(b^t - 1)/(b - 1)$ with $t \ge 1$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Corollary 3.14
(`integers-2026-A12-cor-3-14`). -/
public theorem infinite_riesel_repunits_mod_two_pow_64_sub_one {b : ℕ}
    (hb : b ≡ 16518444216571 [MOD 18446744073709551615]) :
    {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧ N = repstring b 1 0 t ∧ IsRieselNumber N}.Infinite := by
  have hPq : 2753074036095 * 6700417 = 18446744073709551615 := by decide
  have hb2 : 2 ≤ b := by
    have hmod : b % 18446744073709551615 = 16518444216571 := by
      have h : b % 18446744073709551615
          = 16518444216571 % 18446744073709551615 := hb
      rwa [Nat.mod_eq_of_lt
        (by decide : 16518444216571 < 18446744073709551615)] at h
    have hle := Nat.mod_le b 18446744073709551615
    omega
  rw [← hPq] at hb
  have hbP : b ≡ 1 [MOD 2753074036095] :=
    (hb.of_dvd (Nat.dvd_mul_right 2753074036095 6700417)).trans (by decide)
  have hbq : b ≡ 6692726 [MOD 6700417] :=
    (hb.of_dvd (Nat.dvd_mul_left 6700417 2753074036095)).trans (by decide)
  have hpowM : b ^ 2233472 ≡ 1 [MOD 6700417] :=
    (hbq.pow 2233472).trans
      infinite_riesel_repunits_mod_two_pow_64_sub_one.pow_chain
  have hbq1 : ¬ b ≡ 1 [MOD 6700417] := by
    have hr1 : ¬ 6692726 ≡ 1 [MOD 6700417] := by decide
    exact fun h => hr1 (hbq.symm.trans h)
  obtain ⟨t0, ht0P, ht0M⟩ :=
    Nat.chineseRemainder (n := 2753074036095) (m := 2233472) (by decide)
      (2753074036095 - 1) 1
  have ht0P' : t0 % 2753074036095 = 2753074036095 - 1 := by
    have h : t0 % 2753074036095
        = (2753074036095 - 1) % 2753074036095 := ht0P
    rwa [Nat.mod_eq_of_lt
      (show 2753074036095 - 1 < 2753074036095 by decide)] at h
  have ht0M' : t0 % 2233472 = 1 := by
    have h : t0 % 2233472 = 1 % 2233472 := ht0M
    rwa [Nat.mod_eq_of_lt (show (1 : ℕ) < 2233472 by decide)] at h
  have hresP : ∀ k : ℕ, (t0 + 2753074036095 * 2233472 * k) % 2753074036095
      = 2753074036095 - 1 := by
    intro k
    have e : 2753074036095 * 2233472 * k
        = 2753074036095 * (2233472 * k) := by ring
    rw [e, Nat.add_mul_mod_self_left, ht0P']
  have hresM : ∀ k : ℕ, (t0 + 2753074036095 * 2233472 * k) % 2233472 = 1 := by
    intro k
    have e : 2753074036095 * 2233472 * k
        = 2233472 * (2753074036095 * k) := by ring
    rw [e, Nat.add_mul_mod_self_left, ht0M']
  have hmem : ∀ k : ℕ, repstring b 1 0 (t0 + 2753074036095 * 2233472 * k) ∈
      {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧ N = repstring b 1 0 t ∧ IsRieselNumber N} := by
    intro k
    have ht1k : 1 ≤ t0 + 2753074036095 * 2233472 * k :=
      infinite_riesel_repunits_mod_two_pow_64_sub_one.one_le_of_modM (hresM k)
    exact ⟨t0 + 2753074036095 * 2233472 * k, ht1k, rfl,
      infinite_riesel_repunits_mod_two_pow_64_sub_one.isRiesel_of_residues hb2 hbP
        (hresP k) (hresM k) hpowM hbq1⟩
  have hNmono : StrictMono (fun t => repstring b 1 0 t) := by
    apply strictMono_nat_of_lt_succ
    intro t
    have hstep : repstring b 1 0 (t + 1) = repstring b 1 0 t + b ^ t := by
      simp only [infinite_riesel_repunits_mod_two_pow_64_sub_one.repunit_eq_sum hb2,
        Finset.sum_range_succ]
    have hpos : (1 : ℕ) ≤ b ^ t := Nat.one_le_pow t b (by omega)
    exact infinite_riesel_repunits_mod_two_pow_64_sub_one.lt_of_eq_add_pos hstep
      hpos
  have hmono : StrictMono
      (fun k => repstring b 1 0 (t0 + 2753074036095 * 2233472 * k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hlt : t0 + 2753074036095 * 2233472 * k
        < t0 + 2753074036095 * 2233472 * (k + 1) := by
      have hPM : (1 : ℕ) ≤ 2753074036095 * 2233472 := by decide
      have e : t0 + 2753074036095 * 2233472 * (k + 1)
          = (t0 + 2753074036095 * 2233472 * k)
            + 2753074036095 * 2233472 := by ring
      exact infinite_riesel_repunits_mod_two_pow_64_sub_one.lt_of_eq_add_pos e hPM
    exact hNmono hlt
  exact Set.infinite_of_injective_forall_mem hmono.injective hmem

open infinite_riesel_repunits_mod_two_pow_64_sub_one (repunit_eq_sum)

private theorem repunit_cast_eq_sum {b t d : ℕ} (hb : 2 ≤ b) :
    (repstring b 1 0 t : ZMod d) = ∑ i ∈ Finset.range t, (b : ZMod d) ^ i := by
  simp only [repunit_eq_sum hb, Nat.cast_sum, Nat.cast_pow]

/-- **Powers of two modulo a divisor of a Mersenne number.** For natural numbers $d$ and $n$,
$2^n$ is $1$ in `ZMod d` if and only if $d$ divides the integer $2^n - 1$. -/
public theorem two_pow_eq_one_iff_int_dvd {d n : ℕ} :
    (2 : ZMod d) ^ n = 1 ↔ (d : ℤ) ∣ (2 : ℤ) ^ n - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one, sub_eq_zero]

private theorem odd_of_primitive_two_pow_sub_one {n d : ℕ}
    (h : IntegerSequence.IsPrimitivePrimeDivisor (fun m => (2 : ℤ) ^ m - 1) n d) : Odd d := by
  apply h.prime.odd_of_ne_two
  rintro rfl
  have hz : (2 : ZMod 2) ^ n = 1 := two_pow_eq_one_iff_int_dvd.2 h.dvd
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [htwo, zero_pow (Nat.ne_of_gt h.one_le)] at hz
  exact zero_ne_one hz

/-- **A primitive prime divisor sees $-1$ at the half-period.** If $d$ is a primitive prime
 divisor of the sequence $m \mapsto 2^m - 1$ at index $2^{j+1}$, then $2^{2^j}$ is $-1$ modulo $d$.
-/
public theorem two_pow_half_period {d j : ℕ}
    (h : IntegerSequence.IsPrimitivePrimeDivisor
      (fun m => (2 : ℤ) ^ m - 1) (2 ^ (j + 1)) d) :
    (2 : ZMod d) ^ (2 ^ j) = -1 := by
  let : Fact d.Prime := ⟨h.prime⟩
  have hfull : (2 : ZMod d) ^ (2 ^ (j + 1)) = 1 := two_pow_eq_one_iff_int_dvd.2 h.dvd
  rw [pow_succ (2 : ℕ) j, pow_mul, pow_two] at hfull
  refine (mul_self_eq_one_iff.mp hfull).resolve_left fun heq => ?_
  apply h.not_dvd_of_lt Nat.one_le_two_pow _ (two_pow_eq_one_iff_int_dvd.1 heq)
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := j)
  omega

-- A positive length congruent to one modulo this period makes the repunit one modulo q.
private theorem exists_repunit_one_period {b q P : ℕ} (hb : 2 ≤ b) (hq : q.Prime)
    (hPq : Nat.Coprime P q)
    (hcase : q ∣ b ∨ b ≡ 1 [MOD q] ∨
      (¬ q ∣ b ∧ ¬ b ≡ 1 [MOD q] ∧ Nat.Coprime P (orderOf (b : ZMod q)))) :
    ∃ M : ℕ, 0 < M ∧ Nat.Coprime P M ∧
      ∀ t : ℕ, 0 < t → t ≡ 1 [MOD M] → (repstring b 1 0 t : ZMod q) = 1 := by
  rcases hcase with hbq | hbq | ⟨hbq0, hbq1, hcop⟩
  · refine ⟨1, zero_lt_one, Nat.coprime_one_right _, fun t ht _ => ?_⟩
    rw [repunit_cast_eq_sum hb, (ZMod.natCast_eq_zero_iff _ _).2 hbq, zero_geom_sum,
      ite_eq_right ht.ne']
  · refine ⟨q, hq.pos, hPq, fun t _ htq => ?_⟩
    have hb1 : (b : ZMod q) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff b 1 q).2 hbq
    have ht1 : (t : ZMod q) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff t 1 q).2 htq
    simpa [repunit_cast_eq_sum hb, hb1] using ht1
  · let : Fact q.Prime := ⟨hq⟩
    let : NeZero q := ⟨hq.ne_zero⟩
    have hb0 : (b : ZMod q) ≠ 0 := fun h => hbq0 ((ZMod.natCast_eq_zero_iff _ _).1 h)
    have hb1 : (b : ZMod q) ≠ 1 := fun h =>
      hbq1 ((ZMod.natCast_eq_natCast_iff b 1 q).1 (by simpa using h))
    have hM : 0 < orderOf (b : ZMod q) := by
      simpa only [← orderOf_units, Units.val_mk0] using orderOf_pos (Units.mk0 _ hb0)
    refine ⟨orderOf (b : ZMod q), hM, hcop, fun t _ ht => ?_⟩
    have hpow : (b : ZMod q) ^ t = b := by
      simpa only [pow_one] using pow_eq_pow_of_modEq ht (pow_orderOf_eq_one (b : ZMod q))
    apply mul_right_cancel₀ (sub_ne_zero.mpr hb1)
    rw [repunit_cast_eq_sum hb, geom_sum_mul, hpow, one_mul]

/-- **Infinitely many Riesel repunits from primitive divisors of $2^{2^j} - 1$.** Let $\tau$ be a
natural number. For $1 \le j \le \tau$ let $p_j$ be a primitive prime divisor of $2^{2^j} - 1$ in
the sequence $(2^m - 1)_{m \ge 0}$, let $q \ne p_\tau$ be a primitive prime divisor of
$2^{2^\tau} - 1$ in the same sequence, and put $P = p_1 \cdots p_\tau$. Let $b > 2$ be a natural
number with $b \equiv 1 \pmod P$, and suppose that (i) $q \mid b$, or (ii) $b \equiv 1 \pmod q$, or
(iii) $q \nmid b$, $b \not\equiv 1 \pmod q$ and $\gcd(P, \operatorname{ord}_q(b)) = 1$, where
$\operatorname{ord}_q(b)$ is the multiplicative order of $b$ modulo $q$. Then there are infinitely
many Riesel numbers among the $b$-repunits $(b^t - 1)/(b - 1)$ with $t \ge 1$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 3.13
(`integers-2026-A12-thm-3-13`). -/
public theorem infinite_riesel_repunits_of_primitive_divisors (τ : ℕ) (p : ℕ → ℕ)
    (hp : ∀ j ∈ Finset.Icc 1 τ,
      IntegerSequence.IsPrimitivePrimeDivisor (fun m => (2 : ℤ) ^ m - 1) (2 ^ j) (p j))
    (q : ℕ) (hq : IntegerSequence.IsPrimitivePrimeDivisor (fun m => (2 : ℤ) ^ m - 1) (2 ^ τ) q)
    (hqp : q ≠ p τ) (b : ℕ) (hb : 2 < b) (hbP : b ≡ 1 [MOD ∏ j ∈ Finset.Icc 1 τ, p j])
    (hcase : q ∣ b ∨ b ≡ 1 [MOD q] ∨
      (¬ q ∣ b ∧ ¬ b ≡ 1 [MOD q] ∧
        Nat.Coprime (∏ j ∈ Finset.Icc 1 τ, p j) (orderOf (b : ZMod q)))) :
    {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧ N = repstring b 1 0 t ∧ IsRieselNumber N}.Infinite := by
  let S := Finset.Icc 1 τ
  let P := ∏ j ∈ S, p j
  have hb2 : 2 ≤ b := by omega
  have hP2 : Nat.Coprime P 2 := Nat.coprime_prod_left_iff.2 fun j hj =>
    (odd_of_primitive_two_pow_sub_one (hp j hj)).coprime_two_right
  have hPpos : 0 < P := by
    obtain ⟨k, hk⟩ := hP2.odd_of_right
    omega
  have hPq : Nat.Coprime P q := by
    refine Nat.coprime_prod_left_iff.2 fun j hj =>
      (Nat.coprime_primes (hp j hj).prime hq.prime).2 ?_
    intro heq
    have hsame : 2 ^ j = (2 : ℕ) ^ τ := (heq ▸ hp j hj).unique hq
    have hjτ : j = τ := pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide) hsame
    exact hqp (hjτ ▸ heq.symm)
  obtain ⟨M, hMpos, hPM, hqres⟩ := exists_repunit_one_period hb2 hq.prime hPq hcase
  obtain ⟨t₀, ht₀P, ht₀M⟩ := Nat.chineseRemainder (hP2.mul_right hPM) (P - 1) 1
  apply Set.infinite_iff_exists_gt.2
  intro bound
  -- Shift the CRT solution beyond the desired bound and all candidate divisors.
  let B := max bound (max q (∑ j ∈ S, p j))
  let stride := P * (2 * M)
  let t := t₀ + stride * (B + 1)
  let N := repstring b 1 0 t
  have hstride : 0 < stride := mul_pos hPpos (by omega)
  have hBt : B < t := by
    have hle := Nat.mul_le_mul_right (B + 1) (show 1 ≤ stride from hstride)
    simp only [one_mul] at hle
    dsimp [t]
    omega
  have ht : 0 < t := by omega
  have htN : t ≤ N := repunit_ge_length hb2
  have hshift : stride * (B + 1) ≡ 0 [MOD stride] :=
    Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
  have htP : t ≡ P - 1 [MOD P] :=
    (by simpa only [t, add_zero] using ht₀P.add (hshift.of_dvd (dvd_mul_right P (2 * M))))
  have htM : t ≡ 1 [MOD 2 * M] :=
    (by simpa only [t, add_zero] using ht₀M.add (hshift.of_dvd (dvd_mul_left (2 * M) P)))
  refine ⟨N, ⟨t, ht, rfl, ?_⟩, lt_of_le_of_lt (le_max_left _ _) (hBt.trans_le htN)⟩
  refine ⟨?_, ?_⟩
  · apply ZMod.natCast_eq_one_iff_odd.1
    change (repstring b 1 0 t : ZMod 2) = 1
    rw [repunit_cast_eq_sum hb2]
    rcases Nat.even_or_odd b with he | ho
    · simp [he.natCast_zmod_two, zero_geom_sum, ht.ne']
    · have hodd : (t : ZMod 2) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff t 1 2).2 (htM.of_dvd (dvd_mul_right 2 M))
      simp [ho.natCast_zmod_two, hodd]
  · intro n hn
    have hmul := Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    rw [pow_one] at hmul
    have hsize : N ≤ N * 2 ^ n - 1 := by omega
    have hpos : 1 ≤ N * 2 ^ n := by omega
    have finish (d : ℕ) (hd : d.Prime) (hdB : d ≤ B)
        (hres : (N : ZMod d) * (2 : ZMod d) ^ n = 1) : ¬ (N * 2 ^ n - 1).Prime := by
      have hdvd : d ∣ N * 2 ^ n - 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by
        rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hres,
          sub_self])
      exact Nat.not_prime_of_dvd_of_lt hdvd hd.two_le (by omega)
    by_cases hnτ : 2 ^ τ ∣ n
    · have hNq : (N : ZMod q) = 1 := hqres t ht (htM.of_dvd (dvd_mul_left M 2))
      have hnq : (2 : ZMod q) ^ n = 1 := by
        obtain ⟨c, rfl⟩ := hnτ
        rw [pow_mul, two_pow_eq_one_iff_int_dvd.2 hq.dvd, one_pow]
      exact finish q hq.prime ((le_max_left q _).trans (le_max_right bound _))
        (by rw [hNq, hnq, mul_one])
    · obtain ⟨j, m, ⟨c, hc⟩, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
      have hj : j < τ := by
        by_contra! hj
        exact hnτ (hnm ▸ (pow_dvd_pow 2 hj).trans (dvd_mul_right (2 ^ j) m))
      have hjs : j + 1 ∈ S := Finset.mem_Icc.2 ⟨Nat.succ_pos _, hj⟩
      let d := p (j + 1)
      have hdP : d ∣ P := Finset.dvd_prod_of_mem _ hjs
      have hb1 : (b : ZMod d) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff b 1 d).2 (hbP.of_dvd hdP)
      have hN : (N : ZMod d) = -1 := by
        have htP' : t + 1 ≡ P [MOD P] := by
          simpa only [Nat.sub_add_cancel hPpos] using htP.add_right 1
        have htdiv : P ∣ t + 1 :=
          Nat.modEq_zero_iff_dvd.1 (htP'.trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl P)))
        have hz : (t : ZMod d) + 1 = 0 := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            (ZMod.natCast_eq_zero_iff (t + 1) d).2 (hdP.trans htdiv)
        change (repstring b 1 0 t : ZMod d) = -1
        simpa [repunit_cast_eq_sum hb2, hb1] using eq_neg_of_add_eq_zero_left hz
      have hn2 : (2 : ZMod d) ^ n = -1 := by
        rw [hnm, pow_mul, two_pow_half_period (hp _ hjs)]
        simpa only [one_pow] using (show Odd m from ⟨c, hc⟩).neg_pow (1 : ZMod d)
      have hdB : d ≤ B := (Finset.single_le_sum (fun i _ => Nat.zero_le (p i)) hjs).trans
        ((le_max_right q _).trans (le_max_right bound _))
      exact finish d (hp _ hjs).prime hdB (by rw [hN, hn2, neg_mul_neg, one_mul])

end MetaMathlibExt
