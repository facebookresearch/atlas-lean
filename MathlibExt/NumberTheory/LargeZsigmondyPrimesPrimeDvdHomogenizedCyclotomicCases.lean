/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomic
public import MathlibExt.NumberTheory.PrimitiveDivisor
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicProduct
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimeMul
import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicMemIcc

/-!
# Prime divisors of homogenized cyclotomic values

For coprime `a > b > 0`, `n ≥ 2`, a prime `p ∣ Φₙ(a, b)` and `k` the least
positive integer with `p ∣ aᵏ - bᵏ`: either `p = 2` and `n = 2^β` with
`β ≥ 1`, or `p ≥ 3`, `n = k` with `p` primitive, or `p` is the greatest prime
factor of `n` with `p > 2`, `n = p^β k` with `β ≥ 1`, and `vₚ(Φₙ) = 1`.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 4.
-/

namespace MetaMathlibExt

open Polynomial

private theorem not_dvd_of_coprime_of_dvd_sub_pow {a b p k : ℕ} (hab : a.Coprime b)
    (hp : p.Prime) (hk : 0 < k) (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k) :
    ¬ (p : ℤ) ∣ (a : ℤ) ∧ ¬ (p : ℤ) ∣ (b : ℤ) := by
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : p ∣ a → p ∣ b → False := by
    intro hpa hpb
    have hgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hab] at hgcd
    exact hp.ne_one (Nat.dvd_one.mp hgcd)
  have hnat_of_int_dvd {m : ℕ} (h : (p : ℤ) ∣ (m : ℤ)) : p ∣ m := by
    simpa only [Int.natCast_dvd_natCast] using h
  constructor
  · intro hpa
    have hpow : (p : ℤ) ∣ (a : ℤ) ^ k :=
      hpa.trans (dvd_pow_self (a : ℤ) hk.ne')
    have hbpow : (p : ℤ) ∣ (b : ℤ) ^ k := by
      have hsub := dvd_sub hpow hpk
      simpa only [sub_sub_cancel] using hsub
    have hpb : (p : ℤ) ∣ (b : ℤ) := hpint.dvd_of_dvd_pow hbpow
    exact hcop (hnat_of_int_dvd hpa) (hnat_of_int_dvd hpb)
  · intro hpb
    have hpow : (p : ℤ) ∣ (b : ℤ) ^ k :=
      hpb.trans (dvd_pow_self (b : ℤ) hk.ne')
    have hapow : (p : ℤ) ∣ (a : ℤ) ^ k := by
      have hadd := dvd_add hpk hpow
      simpa only [sub_add_cancel] using hadd
    have hpa : (p : ℤ) ∣ (a : ℤ) := hpint.dvd_of_dvd_pow hapow
    exact hcop (hnat_of_int_dvd hpa) (hnat_of_int_dvd hpb)

private theorem homogenizedCyclotomic_pos {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hn : 0 < n) : 0 < homogenizedCyclotomic n (a : ℤ) (b : ℤ) := by
  have hmem := homogenizedCyclotomic_mem_Icc hb hba hn
  have hbase : (0 : ℤ) < (a : ℤ) - (b : ℤ) := by
    have hlt : (b : ℤ) < (a : ℤ) := by exact_mod_cast hba
    omega
  have hpow : (0 : ℤ) < ((a : ℤ) - (b : ℤ)) ^ Nat.totient n := pow_pos hbase _
  exact lt_of_lt_of_le hpow hmem.1

private theorem padicValInt_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℤ}
    (h0 : ∀ d ∈ s, f d ≠ 0) :
    padicValInt p (∏ d ∈ s, f d) = ∑ d ∈ s, padicValInt p (f d) := by
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := h0 a (Finset.mem_insert_self a s)
    have hs0 : (∏ d ∈ s, f d) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun d hd => h0 d (Finset.mem_insert_of_mem hd))
    rw [padicValInt.mul ha0 hs0]
    rw [ih (fun d hd => h0 d (Finset.mem_insert_of_mem hd))]

private theorem exists_pow_mul_eq_of_prime_dvd {a b n p k : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpΦ : (p : ℤ) ∣ homogenizedCyclotomic n (a : ℤ) (b : ℤ))
    (hk : 0 < k) (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m)
    (hpa : ¬ (p : ℤ) ∣ (a : ℤ)) (hpb : ¬ (p : ℤ) ∣ (b : ℤ)) :
    ∃ β, ¬ p ∣ k ∧ n = p ^ β * k ∧ k < p := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : (((b : ℤ) : ZMod p)) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpb
  have ha_ne : (((a : ℤ) : ZMod p)) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpa
  have hΦ_zero : ((homogenizedCyclotomic n (a : ℤ) (b : ℤ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpΦ
  have hcast := homogenizedCyclotomic_cast (K := ZMod p) n (a : ℤ) (b : ℤ) hb_ne
  rw [hΦ_zero] at hcast
  have hb_pow_ne : (((b : ℤ) : ZMod p)) ^ Nat.totient n ≠ 0 := pow_ne_zero _ hb_ne
  have heval : (cyclotomic n (ZMod p)).eval (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) = 0 := by
    have hmul : (((b : ℤ) : ZMod p)) ^ Nat.totient n *
        (cyclotomic n (ZMod p)).eval (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) = 0 := by
      rw [← hcast]
    exact (mul_eq_zero.mp hmul).resolve_left hb_pow_ne
  have hroot : IsRoot (cyclotomic n (ZMod p)) (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) :=
    heval
  obtain ⟨β, m, hm_ndivd, hn_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm_ne : (m : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hm_ndivd
  have : NeZero (m : ZMod p) := ⟨hm_ne⟩
  have hroot' : IsRoot (cyclotomic (p ^ β * m) (ZMod p))
      (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) := by
    rw [hn_eq] at hroot
    exact hroot
  have hprim_m : IsPrimitiveRoot (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) m :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot'
  have hequiv : ∀ t : ℕ,
      (p : ℤ) ∣ (a : ℤ) ^ t - (b : ℤ) ^ t ↔
        ((((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) ^ t = 1) := by
    intro t
    have hb_pow_ne : ((((b : ℤ) : ZMod p)) ^ t) ≠ 0 := pow_ne_zero _ hb_ne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_pow]
    rw [sub_eq_zero, div_pow]
    exact (div_eq_one_iff_eq hb_pow_ne).symm
  have hωk : ((((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) ^ k = 1) :=
    (hequiv k).mp hpk
  have hωmin : ∀ l : ℕ, 0 < l → l < k →
      ((((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) ^ l ≠ 1) := by
    intro l hl0 hlk h
    exact hkmin l hl0 hlk ((hequiv l).mpr h)
  have hprim_k : IsPrimitiveRoot (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) k :=
    IsPrimitiveRoot.mk_of_lt _ hk hωk hωmin
  have hkm : k = m := hprim_k.unique hprim_m
  have hpk_ndivd : ¬ p ∣ k := by
    rw [hkm]
    exact hm_ndivd
  have hn_eq' : n = p ^ β * k := by
    rw [← hkm] at hn_eq
    exact hn_eq
  have hω_ne : (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) ≠ 0 :=
    div_ne_zero ha_ne hb_ne
  have hk_eq_order : k = orderOf (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) :=
    hprim_k.eq_orderOf
  have horder_dvd : orderOf (((a : ℤ) : ZMod p) / ((b : ℤ) : ZMod p)) ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one hω_ne
  have hk_dvd : k ∣ p - 1 := by
    rw [hk_eq_order]
    exact horder_dvd
  have hk_lt : k < p := by
    have hpos : 0 < p - 1 := by
      have h2 := hp.two_le
      omega
    have hle : k ≤ p - 1 := Nat.le_of_dvd hpos hk_dvd
    have h2 := hp.two_le
    omega
  exact ⟨β, hpk_ndivd, hn_eq', hk_lt⟩

private theorem padicValInt_homogenizedCyclotomic_of_pow_mul {a b n p k β : ℕ}
    (hb : 0 < b) (hba : b < a) (hn0 : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m)
    (hpa : ¬ (p : ℤ) ∣ (a : ℤ)) (hpb : ¬ (p : ℤ) ∣ (b : ℤ))
    (hβ : 1 ≤ β) (hn_eq : n = p ^ β * k) :
    padicValInt p (homogenizedCyclotomic n (a : ℤ) (b : ℤ)) = 1 := by
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (ne_of_gt hβ)
  have hn_eq' : n = p * (p ^ γ * k) := by
    rw [hn_eq, pow_succ', mul_assoc]
  set n' : ℕ := p ^ γ * k with hn'_def
  have hn'pos : 0 < n' := Nat.mul_pos (pow_pos hp.pos _) hk
  have hn_eq'' : n = p * n' := hn_eq'
  have hkn' : k ∣ n' := by
    rw [hn'_def]
    exact dvd_mul_left k (p ^ γ)
  have hnp : (p : ℤ) ∣ (a : ℤ) ^ n' - (b : ℤ) ^ n' := by
    obtain ⟨t, ht⟩ := hkn'
    have hdvd : (a : ℤ) ^ k - (b : ℤ) ^ k ∣ (a : ℤ) ^ n' - (b : ℤ) ^ n' := by
      rw [ht, pow_mul, pow_mul]
      exact sub_dvd_pow_sub_pow _ _ _
    exact hpk.trans hdvd
  have hpa_pow : ¬ (p : ℤ) ∣ (a : ℤ) ^ n' := by
    intro hdvd
    exact hpa ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd)
  have hyx : b ^ n' < a ^ n' := Nat.pow_lt_pow_left hba hn'pos.ne'
  have hle_n' : b ^ n' ≤ a ^ n' := hyx.le
  have hcast_sub_n' : ((a ^ n' - b ^ n' : ℕ) : ℤ) = (a : ℤ) ^ n' - (b : ℤ) ^ n' := by
    rw [Nat.cast_sub hle_n', Nat.cast_pow, Nat.cast_pow]
  have hxy : p ∣ a ^ n' - b ^ n' := by
    have h := hnp
    rw [← hcast_sub_n'] at h
    exact Int.natCast_dvd_natCast.mp h
  have hx : ¬ p ∣ a ^ n' := by
    intro hdvd
    apply hpa_pow
    have h : (p : ℤ) ∣ ((a ^ n' : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    simpa [Nat.cast_pow] using h
  have hLTE_nat : multiplicity p ((a ^ n') ^ p - (b ^ n') ^ p) =
      multiplicity p (a ^ n' - b ^ n') + multiplicity p p := by
    have : Fact p.Prime := ⟨hp⟩
    exact Nat.multiplicity_pow_sub_pow hp_odd hyx hxy hx hp.pos.ne'
  have hmult1 : multiplicity p p = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    exact Nat.Prime.multiplicity_self
  have hle_n : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba.le n
  have hcast_n : (a : ℤ) ^ n - (b : ℤ) ^ n = ((a ^ n - b ^ n : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle_n, Nat.cast_pow, Nat.cast_pow]
  have hcast_n' : (a : ℤ) ^ n' - (b : ℤ) ^ n' = ((a ^ n' - b ^ n' : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle_n', Nat.cast_pow, Nat.cast_pow]
  have hpow_a : (a ^ n' : ℕ) ^ p = a ^ n := by
    rw [← pow_mul, mul_comm n' p, ← hn_eq'']
  have hpow_b : (b ^ n' : ℕ) ^ p = b ^ n := by
    rw [← pow_mul, mul_comm n' p, ← hn_eq'']
  have hval_eq : padicValInt p ((a : ℤ) ^ n - (b : ℤ) ^ n) =
      padicValInt p ((a : ℤ) ^ n' - (b : ℤ) ^ n') + 1 := by
    rw [hcast_n, hcast_n', padicValInt.of_nat, padicValInt.of_nat, ← hpow_a,
      ← hpow_b, hLTE_nat, hmult1]
  have hΦne : ∀ d : ℕ, 0 < d → homogenizedCyclotomic d (a : ℤ) (b : ℤ) ≠ 0 := by
    intro d hd
    exact ne_of_gt (homogenizedCyclotomic_pos hb hba hd)
  have hsum_n : padicValInt p ((a : ℤ) ^ n - (b : ℤ) ^ n) =
      ∑ d ∈ n.divisors, padicValInt p (homogenizedCyclotomic d (a : ℤ) (b : ℤ)) := by
    have hprod := prod_divisors_homogenizedCyclotomic hn0 (a : ℤ) (b : ℤ)
    rw [← hprod]
    exact padicValInt_prod hp (fun d hd => hΦne d (Nat.pos_of_mem_divisors hd))
  have hsum_n' : padicValInt p ((a : ℤ) ^ n' - (b : ℤ) ^ n') =
      ∑ d ∈ n'.divisors, padicValInt p (homogenizedCyclotomic d (a : ℤ) (b : ℤ)) := by
    have hprod := prod_divisors_homogenizedCyclotomic hn'pos (a : ℤ) (b : ℤ)
    rw [← hprod]
    exact padicValInt_prod hp (fun d hd => hΦne d (Nat.pos_of_mem_divisors hd))
  have hdiv_n' : n' ∣ n := by
    rw [hn_eq'']
    exact dvd_mul_left n' p
  have hsub : n'.divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd hn0.ne' hdiv_n'
  have hsdiff := Finset.sum_sdiff hsub
    (f := fun d => padicValInt p (homogenizedCyclotomic d (a : ℤ) (b : ℤ)))
  have hsum_diff : (∑ d ∈ n.divisors \ n'.divisors,
      padicValInt p (homogenizedCyclotomic d (a : ℤ) (b : ℤ))) = 1 := by
    omega
  have hlt_n' : n' < n := by
    rw [hn_eq'']
    exact lt_mul_of_one_lt_left hn'pos hp.one_lt
  have h_ndivd : ¬ n ∣ n' := by
    intro hdvd
    have hle := Nat.le_of_dvd hn'pos hdvd
    omega
  have hnotmem : n ∉ n'.divisors := fun h => h_ndivd (Nat.dvd_of_mem_divisors h)
  have hmem_self : n ∈ n.divisors := n.mem_divisors_self hn0.ne'
  have hmem_n : n ∈ n.divisors \ n'.divisors :=
    Finset.mem_sdiff.mpr ⟨hmem_self, hnotmem⟩
  have h0 : ∀ d ∈ n.divisors \ n'.divisors, d ≠ n →
      padicValInt p (homogenizedCyclotomic d (a : ℤ) (b : ℤ)) = 0 := by
    intro d hd hdn
    rw [Finset.mem_sdiff] at hd
    obtain ⟨hd_n, hd_n'⟩ := hd
    have hdvd_n : d ∣ n := Nat.dvd_of_mem_divisors hd_n
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_n
    have hndvd_n' : ¬ d ∣ n' := by
      intro hdvd
      exact hd_n' (Nat.mem_divisors.mpr ⟨hdvd, hn'pos.ne'⟩)
    apply padicValInt.eq_zero_of_not_dvd
    intro hpΦd
    obtain ⟨j, _, hd_eq, _⟩ :=
      exists_pow_mul_eq_of_prime_dvd hd_pos hp hpΦd hk hpk hkmin hpa hpb
    have hdvd_pow : p ^ j * k ∣ p ^ (γ + 1) * k := by
      rw [← hd_eq, ← hn_eq]
      exact hdvd_n
    have hpow_dvd : p ^ j ∣ p ^ (γ + 1) := by
      have h := (mul_dvd_mul_iff_right hk.ne').mp hdvd_pow
      exact h
    have hj_le : j ≤ γ + 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd
    have hj_ge : γ + 1 ≤ j := by
      by_contra hlt
      have hj_le' : j ≤ γ := by omega
      have hpow_le : p ^ j ∣ p ^ γ := pow_dvd_pow p hj_le'
      have hdvd_n' : d ∣ n' := by
        rw [hd_eq, hn'_def]
        exact mul_dvd_mul_right hpow_le k
      exact hndvd_n' hdvd_n'
    have hj_eq : j = γ + 1 := le_antisymm hj_le hj_ge
    have hd_eq_n : d = n := by
      rw [hd_eq, hj_eq, ← hn_eq]
    exact hdn hd_eq_n
  have hsum_single := Finset.sum_eq_single_of_mem n hmem_n h0
  rw [hsum_single] at hsum_diff
  exact hsum_diff

/-- **Prime divisors of homogenized cyclotomic values.** Let $a > b$ be coprime positive
integers, let $n \ge 2$, let $\Phi_n(a, b)$ be the homogenized cyclotomic value, let $p$ be a
prime dividing $\Phi_n(a, b)$, and let $k$ be the least positive integer such that $p$ divides
$a^k - b^k$. Then one of the following holds: (i) $p = 2$ and $n = 2^\beta$ for some
$\beta \ge 1$; (ii) $p \ge 3$, $n = k$, and $p$ is a primitive prime divisor of the term
$a^n - b^n$ of the sequence $(a^m - b^m)_{m \ge 0}$; (iii) $p$ is the greatest prime factor of
$n$, $p > 2$, $n = p^\beta k$ for some $\beta \ge 1$, and the $p$-adic valuation of
$\Phi_n(a, b)$ is $1$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 4. -/
public theorem prime_dvd_homogenizedCyclotomic_cases {a b n p k : ℕ} (hb : 0 < b)
    (hba : b < a) (hab : a.Coprime b) (hn : 2 ≤ n) (hp : p.Prime)
    (hpΦ : (p : ℤ) ∣ homogenizedCyclotomic n a b) (hk : 0 < k)
    (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m) :
    (p = 2 ∧ ∃ β, 1 ≤ β ∧ n = 2 ^ β) ∨
      (3 ≤ p ∧ n = k ∧
        IntegerSequence.IsPrimitivePrimeDivisor (fun m => (a : ℤ) ^ m - (b : ℤ) ^ m) n p) ∨
      (p ∈ n.primeFactors ∧ (∀ r ∈ n.primeFactors, r ≤ p) ∧ 2 < p ∧
        (∃ β, 1 ≤ β ∧ n = p ^ β * k) ∧ padicValInt p (homogenizedCyclotomic n a b) = 1)
    := by
  have hn0 : 0 < n := by omega
  have hΦpos : 0 < homogenizedCyclotomic n (a : ℤ) (b : ℤ) :=
    homogenizedCyclotomic_pos hb hba hn0
  have hΦne : homogenizedCyclotomic n (a : ℤ) (b : ℤ) ≠ 0 := ne_of_gt hΦpos
  have hnotdvd := not_dvd_of_coprime_of_dvd_sub_pow hab hp hk hpk
  obtain ⟨hpa, hpb⟩ := hnotdvd
  rcases eq_or_ne p 2 with rfl | hp2
  · have hna : ¬ 2 ∣ a := by
      intro hdvd
      exact hpa (Int.natCast_dvd_natCast.mpr hdvd)
    have hnb : ¬ 2 ∣ b := by
      intro hdvd
      exact hpb (Int.natCast_dvd_natCast.mpr hdvd)
    have ha : Odd a := Nat.not_even_iff_odd.mp (fun he => hna (even_iff_two_dvd.mp he))
    have hb' : Odd b := Nat.not_even_iff_odd.mp (fun he => hnb (even_iff_two_dvd.mp he))
    have h4 := (padicValInt_two_homogenizedCyclotomic hb hba ha hb' hn0).2.2.2
    have hex : ∃ β, n = 2 ^ β := by
      by_contra hnpow
      have hval : padicValInt 2 (homogenizedCyclotomic n (a : ℤ) (b : ℤ)) = 0 :=
        h4 hnpow
      rw [padicValInt.eq_zero_iff] at hval
      rcases hval with h21 | h0 | hndvd
      · omega
      · exact hΦne h0
      · exact hndvd hpΦ
    obtain ⟨β, hβeq⟩ := hex
    have hβ1 : 1 ≤ β := by
      rcases Nat.eq_zero_or_pos β with rfl | hpos
      · simp at hβeq
        omega
      · exact hpos
    exact Or.inl ⟨rfl, β, hβ1, hβeq⟩
  · have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      omega
    obtain ⟨β, _, hn_eq, hk_lt⟩ :=
      exists_pow_mul_eq_of_prime_dvd hn0 hp hpΦ hk hpk hkmin hpa hpb
    rcases Nat.eq_zero_or_pos β with rfl | hβpos
    · have hnk : n = k := by
        simpa using hn_eq
      have hn1 : 1 ≤ n := by omega
      have hp2le : 2 ≤ p := hp.two_le
      have hdvd : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := by
        rw [hnk]
        exact hpk
      have hmin : ∀ s : ℕ, 1 ≤ s → s < n → ¬ (p : ℤ) ∣ (a : ℤ) ^ s - (b : ℤ) ^ s := by
        intro s hs0 hsn
        rw [hnk] at hsn
        exact hkmin s hs0 hsn
      have hprim : IntegerSequence.IsPrimitivePrimeDivisor
          (fun m => (a : ℤ) ^ m - (b : ℤ) ^ m) n p :=
        ⟨hp, hn1, hp2le, hdvd, hmin⟩
      exact Or.inr (Or.inl ⟨hp3, hnk, hprim⟩)
    · have hβ1 : 1 ≤ β := hβpos
      have hpn : p ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p hβpos.ne') k
      have hmem : p ∈ n.primeFactors := hp.mem_primeFactors hpn hn0.ne'
      have hmax : ∀ r ∈ n.primeFactors, r ≤ p := by
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd_n : r ∣ n := Nat.dvd_of_mem_primeFactors hr
        have hr_dvd : r ∣ p ^ β * k := by
          rw [hn_eq] at hr_dvd_n
          exact hr_dvd_n
        rcases hr_prime.dvd_mul.mp hr_dvd with h1 | h2
        · have hrdvd_p : r ∣ p := hr_prime.dvd_of_dvd_pow h1
          have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp hrdvd_p
          rw [heq]
        · have hrk : r ≤ k := Nat.le_of_dvd hk h2
          omega
      have hp2lt : 2 < p := by omega
      have hval : padicValInt p (homogenizedCyclotomic n (a : ℤ) (b : ℤ)) = 1 :=
        padicValInt_homogenizedCyclotomic_of_pow_mul hb hba hn0 hp hp2 hk hpk hkmin
          hpa hpb hβ1 hn_eq
      exact Or.inr (Or.inr ⟨hmem, hmax, hp2lt, ⟨β, hβ1, hn_eq⟩, hval⟩)

end MetaMathlibExt
