/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# A product-congruence characterisation of primes

For integers `M > 1` and `m > 2`, `m` is prime if and only if
`∏ j ∈ Ico 1 m, (M ^ j + 1) ≡ 1 [MOD (M ^ m - 1) / (M - 1)]`. The proof compares the product with
the cyclotomic values `Φ_d (M)` for the divisors `d` of `m`, using that for odd `d` the factors
`ζ ^ j + 1` over a full set of residues multiply to `1` at a primitive `d`-th root of unity `ζ`.

## Main results

* `Nat.prime_iff_prod_pow_add_one_modEq_one`
-/

@[expose] public section

open Finset Polynomial

private lemma root_product_odd {n : ℕ} {ζ : ℂ} (hn : Odd n)
    (hζ : IsPrimitiveRoot ζ n) :
    (∏ j ∈ range n, (ζ ^ j + 1)) = 2 := by
  classical
  have : NeZero n := ⟨hn.pos.ne'⟩
  calc
    (∏ j ∈ range n, (ζ ^ j + 1)) =
        ∏ z ∈ nthRootsFinset n (1 : ℂ), (1 + z) := by
      refine prod_bij (fun j _ => ζ ^ j) ?_ ?_ ?_ ?_
      · intro j hj
        apply (mem_nthRootsFinset hn.pos 1).mpr
        rw [← pow_mul, Nat.mul_comm j n, pow_mul, hζ.pow_eq_one, one_pow]
      · intro i hi j hj hij
        exact hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) hij
      · intro z hz
        obtain ⟨j, hj, hjz⟩ := hζ.eq_pow_of_pow_eq_one
          ((mem_nthRootsFinset hn.pos 1).mp hz)
        exact ⟨j, mem_range.mpr hj, hjz⟩
      · intro j hj
        exact add_comm _ _
    _ = 2 := by
      simpa only [one_pow, mul_one, one_add_one_eq_two] using
        (IsPrimitiveRoot.pow_add_pow_eq_prod_add_mul (1 : ℂ) 1 hn hζ).symm

private lemma root_product_blocks {R : Type*} [CommRing R] (x : R) {d : ℕ}
    (hx : x ^ d = 1) (c : ℕ) :
    (∏ j ∈ range (c * d), (x ^ j + 1)) =
      (∏ j ∈ range d, (x ^ j + 1)) ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Nat.succ_mul, prod_range_add, ih]
      have hshift : (∏ j ∈ range d, (x ^ (c * d + j) + 1)) =
          ∏ j ∈ range d, (x ^ j + 1) := by
        apply prod_congr rfl
        intro j hj
        rw [pow_add, pow_mul', hx, one_pow, one_mul]
      rw [hshift, pow_succ]

private lemma root_product_Ico {d c : ℕ} {ζ : ℂ} (hd : Odd d) (hc : 0 < c)
    (hζ : IsPrimitiveRoot ζ d) :
    (∏ j ∈ Ico 1 (c * d), (ζ ^ j + 1)) = (2 : ℂ) ^ (c - 1) := by
  have h := root_product_blocks ζ hζ.pow_eq_one c
  rw [root_product_odd hd hζ, prod_range_eq_mul_Ico _ (Nat.mul_pos hc hd.pos)] at h
  simp only [pow_zero, one_add_one_eq_two] at h
  have hp : (2 : ℂ) ^ c = 2 * 2 ^ (c - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hc]
  rw [hp] at h
  exact mul_left_cancel₀ two_ne_zero h

private lemma cyclotomic_dvd_product {d c : ℕ} (hd : Odd d) (hc : 0 < c) :
    cyclotomic d ℤ ∣
      (∏ j ∈ Ico 1 (c * d), (X ^ j + 1)) - (2 : ℤ[X]) ^ (c - 1) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.pos.ne'
  rw [cyclotomic_eq_minpoly hζ hd.pos]
  apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hd.pos)
  simp only [map_sub, map_prod, map_add, map_pow, map_one, map_ofNat, aeval_X,
    sub_eq_zero]
  exact root_product_Ico hd hc hζ

private lemma nat_congruence_of_int_dvd {q : ℤ} {a b : ℕ}
    (h : q ∣ (a : ℤ) - b) : a ≡ b [MOD q.natAbs] := by
  apply Nat.modEq_iff_dvd.mpr
  apply Int.natAbs_dvd.mpr
  exact dvd_sub_comm.mp h

private lemma product_cyclotomic_congruence (M : ℕ) {d c : ℕ}
    (hd : Odd d) (hc : 0 < c) :
    (∏ j ∈ Ico 1 (c * d), (M ^ j + 1)) ≡ 2 ^ (c - 1)
      [MOD ((cyclotomic d ℤ).eval (M : ℤ)).natAbs] := by
  apply nat_congruence_of_int_dvd
  have h := eval_dvd (x := (M : ℤ)) (cyclotomic_dvd_product hd hc)
  simpa only [eval_sub, eval_prod, eval_add, eval_pow, eval_X, eval_one,
    eval_ofNat, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat] using h

private lemma cyclotomic_value_dvd_geom (M : ℕ) {d m : ℕ} (hd : d ≠ 1) (hdm : d ∣ m) :
    ((cyclotomic d ℤ).eval (M : ℤ)).natAbs ∣ ∑ j ∈ range m, M ^ j := by
  apply Int.natCast_dvd_natCast.mp
  apply Int.natAbs_dvd.mpr
  have h := eval_dvd (x := (M : ℤ)) (cyclotomic_dvd_geom_sum_of_dvd ℤ hdm hd)
  simpa only [eval_finsetSum, eval_pow, eval_X, Nat.cast_sum, Nat.cast_pow] using h

private lemma geom_sum_double (M w : ℕ) :
    (∑ j ∈ range (2 * w), M ^ j) = (M ^ w + 1) * ∑ j ∈ range w, M ^ j := by
  rw [two_mul, sum_range_add]
  simp_rw [pow_add]
  rw [← mul_sum]
  rw [add_mul, one_mul, add_comm]

private lemma odd_of_product_congruence {M m : ℕ} (hM : 1 < M) (hm : 2 < m)
    (h : (∏ j ∈ Ico 1 m, (M ^ j + 1)) ≡ 1 [MOD ∑ j ∈ range m, M ^ j]) :
    Odd m := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨w, hw⟩
  have hm' : m = 2 * w := by simpa only [two_mul] using hw
  have hwpos : 0 < w := by omega
  have hwlt : w < m := by omega
  have hdiv : M ^ w + 1 ∣ ∑ j ∈ range m, M ^ j := by
    rw [hm', geom_sum_double]
    exact dvd_mul_right _ _
  have hprod : M ^ w + 1 ∣ ∏ j ∈ Ico 1 m, (M ^ j + 1) :=
    dvd_prod_of_mem _ (mem_Ico.mpr ⟨hwpos, hwlt⟩)
  have hone : M ^ w + 1 = 1 := Nat.dvd_one.mp ((h.dvd_iff hdiv).mp hprod)
  have hpow : 0 < M ^ w := pow_pos (by omega) _
  omega

private lemma prime_product_congruence {M m : ℕ} (hM : 1 < M) (hm : 2 < m)
    (hp : m.Prime) :
    (∏ j ∈ Ico 1 m, (M ^ j + 1)) ≡ 1 [MOD (M ^ m - 1) / (M - 1)] := by
  have : Fact m.Prime := ⟨hp⟩
  have he : (cyclotomic m ℤ).eval (M : ℤ) = (∑ j ∈ range m, M ^ j : ℕ) := by
    simp only [cyclotomic_prime, eval_finsetSum, eval_pow, eval_X,
      Nat.cast_sum, Nat.cast_pow]
  have h := product_cyclotomic_congruence M (c := 1) (hp.odd_of_ne_two (by omega))
    zero_lt_one
  simpa only [one_mul, Nat.sub_self, pow_zero, he, Int.natAbs_natCast,
    Nat.geomSum_eq hM m] using h

private lemma prime_of_product_congruence {M m : ℕ} (hM : 1 < M) (hm : 2 < m)
    (h : (∏ j ∈ Ico 1 m, (M ^ j + 1)) ≡ 1 [MOD (M ^ m - 1) / (M - 1)]) :
    m.Prime := by
  rw [← Nat.geomSum_eq hM m] at h
  have hodd : Odd m := odd_of_product_congruence hM hm h
  by_contra hnp
  let c := m.minFac
  let d := m / c
  have hcprime : c.Prime := Nat.minFac_prime (by omega)
  have hc : 1 < c := hcprime.one_lt
  have hclt : c < m := (Nat.not_prime_iff_minFac_lt hm.le).mp hnp
  have hcdiv : c ∣ m := Nat.minFac_dvd m
  have hcd : c * d = m := Nat.mul_div_cancel' hcdiv
  have hddiv : d ∣ m := Nat.div_dvd_of_dvd hcdiv
  have hd : 1 < d := by
    by_contra hle
    have hle' : d ≤ 1 := by omega
    have hl := Nat.mul_le_mul_left c hle'
    rw [hcd, mul_one] at hl
    omega
  have hdodd : Odd d := (Nat.odd_mul.mp (hcd.symm ▸ hodd)).2
  let q := ((cyclotomic d ℤ).eval (M : ℤ)).natAbs
  have hqdiv : q ∣ ∑ j ∈ range m, M ^ j :=
    cyclotomic_value_dvd_geom M hd.ne' hddiv
  have hmod : (∏ j ∈ Ico 1 m, (M ^ j + 1)) ≡ 1 [MOD q] := h.of_dvd hqdiv
  have hblock : (∏ j ∈ Ico 1 m, (M ^ j + 1)) ≡ 2 ^ (c - 1) [MOD q] := by
    simpa only [hcd] using product_cyclotomic_congruence M hdodd (by omega : 0 < c)
  have hdiv : q ∣ 2 ^ (c - 1) - 1 := (hmod.symm.trans hblock).dvd'
  by_cases htwo : M = 2
  · subst M
    have hqpow : q ∣ 2 ^ d - 1 := by
      simpa only [Nat.geomSum_eq (by omega : 2 ≤ 2) d, Nat.reduceSub, Nat.div_one]
        using cyclotomic_value_dvd_geom 2 hd.ne' (dvd_refl d)
    have hcop : m.Coprime (c - 1) :=
      Nat.coprime_of_lt_minFac (by omega) (by change c - 1 < c; omega)
    have hdcop : d.Coprime (c - 1) := hcop.of_dvd_left hddiv
    have hqone : q = 1 := by
      apply Nat.dvd_one.mp
      have hg := Nat.dvd_gcd hqpow hdiv
      rw [Nat.pow_sub_one_gcd_pow_sub_one, hdcop.gcd_eq_one] at hg
      simpa only [pow_one, Nat.reduceSub] using hg
    have hqgt : 1 < q := by
      simpa only [Nat.reduceSub] using
        sub_one_lt_natAbs_cyclotomic_eval (q := 2) hd (by omega)
    omega
  · let p := d.minFac
    have hpprime : p.Prime := Nat.minFac_prime hd.ne'
    have hpdiv : p ∣ d := Nat.minFac_dvd d
    have hcp : c ≤ p := Nat.minFac_le_of_dvd hpprime.two_le (hpdiv.trans hddiv)
    have htotdiv : p - 1 ∣ d.totient := by
      simpa only [Nat.totient_prime hpprime] using Nat.totient_dvd_of_dvd hpdiv
    have htot : c - 1 ≤ d.totient :=
      (Nat.sub_le_sub_right hcp 1).trans
        (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) htotdiv)
    have hbound : 2 ^ (c - 1) < q := calc
      2 ^ (c - 1) ≤ 2 ^ d.totient := Nat.pow_le_pow_right (by omega) htot
      _ ≤ (M - 1) ^ d.totient := Nat.pow_le_pow_left (by omega) _
      _ < q := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hd (by omega)
    have hpos : 0 < 2 ^ (c - 1) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
    have hle := Nat.le_of_dvd hpos hdiv
    omega

namespace Nat

/-- For `1 < M` and `2 < m`, `m` is prime if and only if
`∏ j ∈ Finset.Ico 1 m, (M ^ j + 1) ≡ 1 [MOD (M ^ m - 1) / (M - 1)]`. -/
theorem prime_iff_prod_pow_add_one_modEq_one (M m : ℕ) (hM : 1 < M) (hm : 2 < m) :
    Nat.Prime m ↔
      (∏ j ∈ Finset.Ico 1 m, (M ^ j + 1)) ≡ 1 [MOD (M ^ m - 1) / (M - 1)] := by
  exact ⟨prime_product_congruence hM hm, prime_of_product_congruence hM hm⟩

end Nat
