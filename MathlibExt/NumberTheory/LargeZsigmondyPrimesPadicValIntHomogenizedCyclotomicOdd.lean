/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicProduct
import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicPrimePowMul


/-!
# Odd-prime valuations of homogenized cyclotomic values

For positive integers `a > b` and an odd prime `p` dividing neither argument, the valuation
of `Φ_n(a, b)` is determined by the least positive exponent `k` for which `p ∣ a^k - b^k`.
It equals the valuation of that difference at `n = k`, equals one at `n = p^β k` for `β ≥ 1`,
and vanishes at all other positive indices.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 3 (iv)
(quoted from reference [6]).
-/

namespace MetaMathlibExt

private theorem valuation_at_period {a b : ℤ} {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hne : a ^ k - b ^ k ≠ 0)
    (hmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ a ^ m - b ^ m) :
    padicValInt p (homogenizedCyclotomic k a b) = padicValInt p (a ^ k - b ^ k) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hprod := prod_divisors_homogenizedCyclotomic hk a b
  have hmem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk.ne'⟩
  have heq := (Finset.prod_erase_mul k.divisors
    (fun d ↦ homogenizedCyclotomic d a b) hmem).trans hprod
  have hco : ¬ (p : ℤ) ∣ ∏ d ∈ k.divisors.erase k, homogenizedCyclotomic d a b := by
    rw [Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hp)]
    rintro ⟨d, hd, hpd⟩
    have hd' := Finset.mem_erase.mp hd
    have hdvd := (Nat.mem_divisors.mp hd'.2).1
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hk
    have hdlt := lt_of_le_of_ne (Nat.le_of_dvd hk hdvd) hd'.1
    apply hmin d hdpos hdlt
    exact hpd.trans ((Finset.dvd_prod_of_mem (fun e ↦ homogenizedCyclotomic e a b)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hdpos.ne'⟩)).trans
        (dvd_of_eq (prod_divisors_homogenizedCyclotomic hdpos a b)))
  have hnonzero := mul_ne_zero_iff.mp (heq.symm ▸ hne)
  have hval := congrArg (padicValInt p) heq
  rw [padicValInt.mul hnonzero.1 hnonzero.2, padicValInt.eq_zero_of_not_dvd hco,
    zero_add] at hval
  exact hval

private theorem ratio_pow_eq_one_iff {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hb : (b : ZMod p) ≠ 0) (m : ℕ) :
    ((a : ZMod p) / (b : ZMod p)) ^ m = 1 ↔ (p : ℤ) ∣ a ^ m - b ^ m := by
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_sub, Int.cast_pow, Int.cast_pow,
    sub_eq_zero, div_pow, div_eq_one_iff_eq (pow_ne_zero m hb)]

private theorem valuation_zero_of_other_index {a b : ℤ} {p k n : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hb : (b : ZMod p) ≠ 0) (hn : 0 < n)
    (horder : orderOf ((a : ZMod p) / (b : ZMod p)) = k)
    (hnk : n ≠ k) (hnpow : ¬ ∃ β, 1 ≤ β ∧ n = p ^ β * k) :
    padicValInt p (homogenizedCyclotomic n a b) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  apply padicValInt.eq_zero_of_not_dvd
  intro hd
  obtain ⟨β, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have : NeZero (m : ZMod p) := ⟨fun hz ↦ hm ((ZMod.natCast_eq_zero_iff m p).mp hz)⟩
  have hz := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hd
  rw [homogenizedCyclotomic_cast (K := ZMod p) _ _ _ hb] at hz
  have hroot : (Polynomial.cyclotomic (p ^ β * m) (ZMod p)).IsRoot
      ((a : ZMod p) / (b : ZMod p)) := by
    rw [Polynomial.IsRoot.def, ← hnm]
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)
  have hm' := (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot).eq_orderOf
  rw [horder] at hm'
  subst m
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · exact hnk (by simpa using hnm)
  · exact hnpow ⟨β, hβ, hnm⟩

private theorem valuation_lte_prime_power {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hab : (p : ℤ) ∣ a - b) (ha : ¬ (p : ℤ) ∣ a)
    (hzero : ∀ γ : ℕ, a ^ p ^ γ - b ^ p ^ γ ≠ 0) (γ : ℕ) :
    padicValInt p (a ^ p ^ γ - b ^ p ^ γ) = padicValInt p (a - b) + γ := by
  have h := emultiplicity_pow_prime_pow_sub_pow_prime_pow
    (Nat.prime_iff_prime_int.mp hp) (hp.odd_of_ne_two hp2) hab ha γ
  have hbase : FiniteMultiplicity (p : ℤ) (a - b) :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, by simpa using hzero 0⟩
  have hpow : FiniteMultiplicity (p : ℤ) (a ^ p ^ γ - b ^ p ^ γ) :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hzero γ⟩
  rw [hbase.emultiplicity_eq_multiplicity, hpow.emultiplicity_eq_multiplicity] at h
  have hnat : multiplicity (p : ℤ) (a ^ p ^ γ - b ^ p ^ γ) =
      multiplicity (p : ℤ) (a - b) + γ := by exact_mod_cast h
  simpa only [padicValInt.of_ne_one_ne_zero] using hnat


/-- **$p$-adic valuation of homogenized cyclotomic values at an odd prime.** Let $a > b$ be
positive integers, let $p$ be an odd prime dividing neither $a$ nor $b$, and let $k$ be the least
positive integer such that $p$ divides $a^k - b^k$. Write $v_p$ for the $p$-adic valuation and
$\Phi_n(a, b)$ for the homogenized cyclotomic value. Then for every positive integer $n$:
$v_p(\Phi_n(a, b)) = v_p(a^k - b^k)$ if $n = k$; $v_p(\Phi_n(a, b)) = 1$ if $n = p^\beta k$ for
some $\beta \ge 1$; and $v_p(\Phi_n(a, b)) = 0$ otherwise.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 3 (iv)
(quoted from reference [6]). -/
public theorem padicValInt_homogenizedCyclotomic_odd {a b n p k : ℕ} (hb : 0 < b)
    (hba : b < a) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b)
    (hk : 0 < k) (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m) :
    (n = k → padicValInt p (homogenizedCyclotomic n a b) =
        padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k)) ∧
      ((∃ β, 1 ≤ β ∧ n = p ^ β * k) → padicValInt p (homogenizedCyclotomic n a b) = 1) ∧
      (n ≠ k → (¬ ∃ β, 1 ≤ β ∧ n = p ^ β * k) →
        padicValInt p (homogenizedCyclotomic n a b) = 0)
    := by
  have : Fact p.Prime := ⟨hp⟩
  have hbmod : ((b : ℤ) : ZMod p) ≠ 0 := by
    simpa only [Int.cast_natCast] using
      (fun h : (b : ZMod p) = 0 ↦ hpb ((ZMod.natCast_eq_zero_iff b p).mp h))
  have hamod : ((a : ℤ) : ZMod p) ≠ 0 := by
    simpa only [Int.cast_natCast] using
      (fun h : (a : ZMod p) = 0 ↦ hpa ((ZMod.natCast_eq_zero_iff a p).mp h))
  have horder : orderOf (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) = k := by
    apply (orderOf_eq_iff hk).mpr
    refine ⟨(ratio_pow_eq_one_iff hbmod k).mpr hpk, ?_⟩
    intro m hmk hm heq
    exact hkmin m hm hmk ((ratio_pow_eq_one_iff hbmod m).mp heq)
  have hnotpk : ¬ p ∣ k := by
    intro h
    have hd := ZMod.orderOf_dvd_card_sub_one (div_ne_zero hamod hbmod)
    rw [horder] at hd
    have hpone := hp.one_lt
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (Nat.sub_lt hp.pos (by decide))) (h.trans hd)
  have hdiff : ∀ γ : ℕ,
      ((a : ℤ) ^ p ^ γ) ^ k - ((b : ℤ) ^ p ^ γ) ^ k ≠ 0 := by
    intro γ
    have hlt := Nat.pow_lt_pow_left hba (pow_ne_zero γ hp.ne_zero)
    have hlt' : (b : ℤ) ^ p ^ γ < (a : ℤ) ^ p ^ γ := by exact_mod_cast hlt
    exact sub_ne_zero.mpr (pow_lt_pow_left₀ hlt'
      (pow_nonneg (by exact_mod_cast hb.le) _) hk.ne').ne'
  have hbase : ∀ γ : ℕ,
      padicValInt p (homogenizedCyclotomic k ((a : ℤ) ^ p ^ γ) ((b : ℤ) ^ p ^ γ)) =
        padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) + γ := by
    intro γ
    rw [valuation_at_period hp hk (hdiff γ) (by
      intro m hm hmk hpd
      apply hkmin m hm hmk
      apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
      have hz := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hpd
      simpa only [Int.cast_sub, Int.cast_pow, ZMod.pow_card_pow] using hz)]
    have hpa' : ¬ (p : ℤ) ∣ (a : ℤ) ^ k := by
      intro h
      exact hpa (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))
    have hzero : ∀ t : ℕ, ((a : ℤ) ^ k) ^ p ^ t - ((b : ℤ) ^ k) ^ p ^ t ≠ 0 := by
      intro t
      simpa only [← pow_mul, mul_comm k] using hdiff t
    simpa only [← pow_mul, mul_comm k] using
      valuation_lte_prime_power hp hp2 hpk hpa' hzero γ
  have hphi : ∀ γ : ℕ,
      homogenizedCyclotomic k ((a : ℤ) ^ p ^ γ) ((b : ℤ) ^ p ^ γ) ≠ 0 := by
    intro γ hz
    have hd := Finset.dvd_prod_of_mem
      (fun d ↦ homogenizedCyclotomic d ((a : ℤ) ^ p ^ γ) ((b : ℤ) ^ p ^ γ))
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hk.ne'⟩)
    rw [prod_divisors_homogenizedCyclotomic hk, hz] at hd
    exact hdiff γ (zero_dvd_iff.mp hd)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simpa using hbase 0
  · rintro ⟨β, hβ, rfl⟩
    have hid := (homogenizedCyclotomic_prime_pow_mul (β := β) hp (by omega) hk hnotpk
      (a : ℤ) (b : ℤ)).2
    have hne := mul_ne_zero_iff.mp (hid.symm ▸ hphi β)
    have hv := congrArg (padicValInt p) hid
    rw [padicValInt.mul hne.1 hne.2, hbase (β - 1), hbase β] at hv
    omega
  · exact valuation_zero_of_other_index hp hbmod hn horder

end MetaMathlibExt
