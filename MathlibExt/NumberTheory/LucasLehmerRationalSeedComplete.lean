/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import MathlibExt.NumberTheory.LehmerCompanionMersenneDivisibility
public import MathlibExt.NumberTheory.LehmerCompanionMersennePrimality

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Lucas–Lehmer test with the rational seed `6/5`

Proves Theorem 17 of E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer
Primality Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5.

The sequence is `s_{i+1} = s_i² - 2` computed modulo `M_n = 2ⁿ - 1`, so `s_{k}` is the
`(k - 1)`-fold iterate of `x ↦ x² - 2` from the seed `s_1`. The rational seed `6/5` is read in
`ZMod M_n` as `6 · 5⁻¹`; `5` is a unit modulo `M_n` for odd `n`, since `5 ∣ 2ⁿ - 1` only when
`4 ∣ n`.
-/

namespace MetaMathlibExt

@[expose] public section

namespace lucasLehmerSixDivFive

private abbrev GI (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0

private lemma gi_pow_two_mul_add_conj {R : Type*} [CommRing R] (k : ℕ) :
    (⟨2, 1⟩ : GI R) ^ (2 * k) + (⟨2, -1⟩ : GI R) ^ (2 * k) =
      ⟨(lehmerV 16 5 (2 * k) : R), 0⟩ := by
  induction k using Nat.twoStepInduction with
  | zero =>
    ext <;> simp [lehmerV, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring
  | one =>
    ext <;> simp [lehmerV, sq]
    norm_num
  | more k ih0 ih1 =>
    have hα : (⟨2, 1⟩ : GI R) ^ 2 = ⟨3, 4⟩ := by ext <;> simp [sq] <;> norm_num
    have hβ : (⟨2, -1⟩ : GI R) ^ 2 = ⟨3, -4⟩ := by ext <;> simp [sq] <;> norm_num
    have hα_quad : (⟨3, 4⟩ : GI R) ^ 2 = 6 * ⟨3, 4⟩ - 25 := by
      ext <;> simp [sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num
    have hβ_quad : (⟨3, -4⟩ : GI R) ^ 2 = 6 * ⟨3, -4⟩ - 25 := by
      ext <;> simp [sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num
    have hstep : (⟨2, 1⟩ : GI R) ^ (2 * (k + 2)) + (⟨2, -1⟩ : GI R) ^ (2 * (k + 2)) =
        6 * ((⟨2, 1⟩ : GI R) ^ (2 * (k + 1)) + (⟨2, -1⟩ : GI R) ^ (2 * (k + 1))) -
        25 * ((⟨2, 1⟩ : GI R) ^ (2 * k) + (⟨2, -1⟩ : GI R) ^ (2 * k)) := by
      have e1 : ∀ x : GI R, x ^ (2 * (k + 2)) = (x ^ 2) ^ 2 * x ^ (2 * k) := fun x => by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have e2 : ∀ x : GI R, x ^ (2 * (k + 1)) = x ^ 2 * x ^ (2 * k) := fun x => by
        rw [← pow_add]; congr 1; omega
      rw [e1, e1, e2, e2, hα, hβ, hα_quad, hβ_quad]
      ring
    rw [hstep, ih1, ih0]
    have hrec : lehmerV 16 5 (2 * (k + 2)) =
        6 * lehmerV 16 5 (2 * (k + 1)) - 25 * lehmerV 16 5 (2 * k) := by
      have := lehmerV_add_four 16 5 (2 * k)
      norm_num at this
      simpa only [show 2 * (k + 2) = 2 * k + 4 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega] using this
    rw [hrec]
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

private lemma lehmerV_sixteen_five_double (k : ℕ) :
    lehmerV 16 5 (4 * k) = lehmerV 16 5 (2 * k) ^ 2 - 2 * 5 ^ (2 * k) := by
  have h1 := gi_pow_two_mul_add_conj (R := ℤ) (2 * k)
  have h2 := gi_pow_two_mul_add_conj (R := ℤ) k
  have hprod : (⟨2, 1⟩ : GI ℤ) * ⟨2, -1⟩ = algebraMap ℤ (GI ℤ) 5 := by
    ext <;> simp
  have halg : (⟨2, 1⟩ : GI ℤ) ^ (2 * (2 * k)) + (⟨2, -1⟩ : GI ℤ) ^ (2 * (2 * k)) =
      ((⟨2, 1⟩ : GI ℤ) ^ (2 * k) + (⟨2, -1⟩ : GI ℤ) ^ (2 * k)) ^ 2 -
        2 * ((⟨2, 1⟩ : GI ℤ) * ⟨2, -1⟩) ^ (2 * k) := by
    have e : ∀ x : GI ℤ, x ^ (2 * (2 * k)) = (x ^ (2 * k)) ^ 2 := fun x => by
      rw [← pow_mul]; congr 1; omega
    rw [e, e, mul_pow]
    ring
  rw [hprod, ← map_pow, h2] at halg
  have hre := congrArg QuadraticAlgebra.re (h1.symm.trans halg)
  have h5 : (algebraMap ℤ (GI ℤ) (5 ^ (2 * k))).re = 5 ^ (2 * k) := rfl
  have h5i : (algebraMap ℤ (GI ℤ) (5 ^ (2 * k))).im = 0 := rfl
  simpa only [show 2 * (2 * k) = 4 * k by omega, sq, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    h5, h5i, zero_mul, mul_zero, sub_zero, add_zero, Int.cast_id] using hre

private lemma mersenne_mod_five_of_mod_four {n : ℕ} :
    (n % 4 = 3 → mersenne n % 5 = 2) ∧ (n % 4 = 1 → mersenne n % 5 = 1) := by
  have h2pow : ∀ k : ℕ, 2 ^ (4 * k) % 5 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, Nat.mul_mod, ih]
      norm_num
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  constructor
  · intro hn
    have hpow : 2 ^ n % 5 = 3 := by
      rw [show n = 4 * (n / 4) + 3 by omega, pow_add, Nat.mul_mod, h2pow]
      norm_num
    dsimp [mersenne]
    omega
  · intro hn
    have hpow : 2 ^ n % 5 = 2 := by
      rw [show n = 4 * (n / 4) + 1 by omega, pow_add, Nat.mul_mod, h2pow]
      norm_num
    dsimp [mersenne]
    omega

private lemma coprime_mersenne_five {n : ℕ} (hodd : n % 4 = 3 ∨ n % 4 = 1) :
    Nat.Coprime (mersenne n) 5 := by
  have hmod := mersenne_mod_five_of_mod_four (n := n)
  have hne : ¬ 5 ∣ mersenne n := by
    rcases hodd with h | h
    · have := hmod.1 h; omega
    · have := hmod.2 h; omega
  exact ((Nat.prime_five).coprime_iff_not_dvd.mpr hne).symm

private lemma lehmerV_pow_eq_mul_iterate {m : ℕ} (h5 : Nat.Coprime m 5) (k : ℕ) :
    (lehmerV 16 5 (2 ^ (k + 1)) : ZMod m) =
      (5 : ZMod m) ^ (2 ^ k) * (fun x : ZMod m => x ^ 2 - 2)^[k] (6 * 5⁻¹) := by
  have hu5 : IsUnit (5 : ZMod m) := (ZMod.isUnit_iff_coprime 5 m).mpr h5.symm
  have hu : (5 : ZMod m) * 5⁻¹ = 1 := ZMod.mul_inv_of_unit 5 hu5
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Function.iterate_zero, id_eq]
    have h2 : lehmerV 16 5 2 = 6 := by decide
    rw [h2]
    push_cast
    calc (6 : ZMod m) = 6 * (5 * 5⁻¹) := by rw [hu, mul_one]
      _ = 5 * (6 * 5⁻¹) := by ring
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hdbl : lehmerV 16 5 (2 ^ (k + 1 + 1)) =
        lehmerV 16 5 (2 ^ (k + 1)) ^ 2 - 2 * 5 ^ (2 ^ (k + 1)) := by
      have := lehmerV_sixteen_five_double (2 ^ k)
      simpa only [show 4 * 2 ^ k = 2 ^ (k + 1 + 1) by ring,
        show 2 * 2 ^ k = 2 ^ (k + 1) by ring] using this
    rw [hdbl]
    push_cast
    rw [ih]
    have hpow : (5 : ZMod m) ^ (2 ^ (k + 1)) = ((5 : ZMod m) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul]; congr 1
    rw [hpow]
    ring

private lemma dvd_lehmerV_iff_iterate_eq_zero {m : ℕ} (h5 : Nat.Coprime m 5) (k : ℕ) :
    (m : ℤ) ∣ lehmerV 16 5 (2 ^ (k + 1)) ↔
      (fun x : ZMod m => x ^ 2 - 2)^[k] (6 * 5⁻¹) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, lehmerV_pow_eq_mul_iterate h5 k]
  have hu : IsUnit ((5 : ZMod m) ^ (2 ^ k)) :=
    IsUnit.pow _ ((ZMod.isUnit_iff_coprime 5 m).mpr h5.symm)
  exact hu.mul_right_eq_zero

private lemma gi_charP (p : ℕ) [Fact p.Prime] : CharP (GI (ZMod p)) p :=
  ⟨fun k => by
    rw [← ZMod.natCast_eq_zero_iff]
    refine ⟨fun h => ?_, fun h => by ext <;> simp [h]⟩
    simpa [QuadraticAlgebra.re_natCast] using congrArg QuadraticAlgebra.re h⟩

private lemma gi_pow_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y : ZMod p) :
    (⟨x, y⟩ : GI (ZMod p)) ^ p =
      if p % 4 = 1 then ⟨x, y⟩ else ⟨x, -y⟩ := by
  have : CharP (GI (ZMod p)) p := gi_charP p
  have hdecomp : (⟨x, y⟩ : GI (ZMod p)) =
      algebraMap (ZMod p) (GI (ZMod p)) x +
        algebraMap (ZMod p) (GI (ZMod p)) y * QuadraticAlgebra.omega := by
    ext <;> simp
  have hω2 : (QuadraticAlgebra.omega : GI (ZMod p)) ^ 2 = -1 := by
    ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hp_odd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hωp : (QuadraticAlgebra.omega : GI (ZMod p)) ^ p =
      (-1 : GI (ZMod p)) ^ (p / 2) * QuadraticAlgebra.omega := by
    calc (QuadraticAlgebra.omega : GI (ZMod p)) ^ p
        = QuadraticAlgebra.omega ^ (2 * (p / 2) + 1) := by congr 1; omega
      _ = (QuadraticAlgebra.omega ^ 2) ^ (p / 2) * QuadraticAlgebra.omega := by
          rw [pow_add, pow_mul, pow_one]
      _ = (-1 : GI (ZMod p)) ^ (p / 2) * QuadraticAlgebra.omega := by rw [hω2]
  rw [hdecomp, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card, hωp]
  split_ifs with h4
  · have heven : Even (p / 2) := ⟨p / 4, by omega⟩
    rw [heven.neg_one_pow, one_mul]
  · have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
    rw [hodd.neg_one_pow]
    ext <;> simp

private lemma mersenne_prime_of_dvd_lehmerV_half {n : ℕ} (h5 : 5 ≤ n)
    (hcop5 : Nat.Coprime (mersenne n) 5)
    (hV : (mersenne n : ℤ) ∣ lehmerV 16 5 (2 ^ (n - 2))) :
    (mersenne n).Prime := by
  by_contra hnp
  let m := mersenne n
  have hm1 : 1 < m := one_lt_mersenne.mpr (by omega)
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ m := Nat.minFac_dvd m
  have hpsq : p * p ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hp2 : p ≠ 2 := by
    intro h2
    have h2m : 2 ∣ m := h2 ▸ hpd
    have hm_odd : m % 2 = 1 := by
      dsimp [m, mersenne]
      obtain ⟨k, hk⟩ : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega
  have hp5 : p ≠ 5 := by
    intro h5eq
    have h5m : 5 ∣ m := h5eq ▸ hpd
    have := Nat.dvd_gcd h5m (dvd_refl 5)
    rw [hcop5] at this
    omega
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    rw [show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h0
    exact hp5 ((Nat.prime_five.dvd_iff_eq hp.ne_one).mp h0).symm
  let α : GI (ZMod p) := ⟨2, 1⟩
  let β : GI (ZMod p) := ⟨2, -1⟩
  have hαβ : α * β = algebraMap (ZMod p) (GI (ZMod p)) 5 := by
    ext <;> simp <;> norm_num
  have h5inv : algebraMap (ZMod p) (GI (ZMod p)) 5 *
      algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h5_ne, map_one]
  let u : (GI (ZMod p))ˣ :=
    { val := α ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹
      inv := β ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹
      val_inv := by
        calc _ = (α * β * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 1 := by rw [hαβ, h5inv, one_pow]
      inv_val := by
        calc _ = (α * β * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 1 := by rw [hαβ, h5inv, one_pow] }
  have hsum0 : α ^ (2 ^ (n - 2)) + β ^ (2 ^ (n - 2)) = 0 := by
    have hgi := gi_pow_two_mul_add_conj (R := ZMod p) (2 ^ (n - 3))
    rw [show 2 * 2 ^ (n - 3) = 2 ^ (n - 2) by rw [← pow_succ']; congr 1; omega] at hgi
    have hzero : (lehmerV 16 5 (2 ^ (n - 2)) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (Int.natCast_dvd_natCast.mpr hpd).trans hV
    rw [hgi, hzero]
    ext <;> simp
  have hu_pow_neg : u ^ (2 ^ (n - 2)) = -1 := by
    apply Units.ext
    have h6 : (u : GI (ZMod p)) ^ (2 ^ (n - 2)) + 1 = 0 := by
      have hmul2 := congrArg
        (· * (α * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ (2 ^ (n - 2))) hsum0
      have hαsq : α ^ (2 ^ (n - 2)) *
          (α * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ (2 ^ (n - 2)) =
          (u : GI (ZMod p)) ^ (2 ^ (n - 2)) := by
        rw [← mul_pow]; congr 1; dsimp [u]; ring
      have hβα : β ^ (2 ^ (n - 2)) *
          (α * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ (2 ^ (n - 2)) = 1 := by
        rw [← mul_pow, show β * (α * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) = 1 by
          rw [← mul_assoc, mul_comm β α, hαβ, h5inv], one_pow]
      rw [add_mul, hαsq, hβα, zero_mul] at hmul2
      exact hmul2
    simpa [Units.val_pow_eq_pow_val] using eq_neg_of_add_eq_zero_left h6
  have hneg_ne_one : (-1 : (GI (ZMod p))ˣ) ≠ 1 := by
    intro h
    have hre := congrArg (fun x : (GI (ZMod p))ˣ => (x : GI (ZMod p)).re) h
    simp only [Units.val_neg, Units.val_one, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.re_one] at hre
    have h20 : (2 : ZMod p) = 0 := by linear_combination -hre
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h20
    exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h20).symm
  have hord : orderOf u = 2 ^ (n - 1) := by
    have hpow1 : u ^ (2 ^ (n - 1)) = 1 := by
      rw [show 2 ^ (n - 1) = 2 ^ (n - 2) * 2 by rw [← pow_succ]; congr 1; omega,
        pow_mul, hu_pow_neg]
      norm_num
    have hnot : u ^ (2 ^ (n - 2)) ≠ 1 := by rw [hu_pow_neg]; exact hneg_ne_one
    rw [show n - 1 = (n - 2) + 1 by omega] at hpow1 ⊢
    exact orderOf_eq_prime_pow hnot hpow1
  have hge : 2 ^ (n - 1) - 1 ≤ p := by
    have hαp : α ^ p = if p % 4 = 1 then α else β := gi_pow_prime p hp2 2 1
    have h5p : algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹ ^ p =
        algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹ := by
      rw [← map_pow, ZMod.pow_card]
    by_cases hp4 : p % 4 = 1
    · have hup : u ^ p = u := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val]
        change (α ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ p =
          α ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹
        rw [mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, hαp, h5p]
        simp only [hp4, ↓reduceIte]
      have hu1 : u ^ (p - 1) = 1 := by
        have hmul : u ^ (p - 1) * u = 1 * u := by
          rw [← pow_succ, show p - 1 + 1 = p by omega, hup, one_mul]
        exact mul_right_cancel hmul
      have hdvd : 2 ^ (n - 1) ∣ p - 1 := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hu1
      have hpos : 0 < p - 1 := by have := hp.two_le; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · have hup : u ^ p = u⁻¹ := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val]
        change (α ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹) ^ p =
          β ^ 2 * algebraMap (ZMod p) (GI (ZMod p)) (5 : ZMod p)⁻¹
        rw [mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, hαp, h5p]
        simp only [hp4, ↓reduceIte]
      have hu1 : u ^ (p + 1) = 1 := by rw [pow_succ, hup, inv_mul_cancel]
      have hdvd : 2 ^ (n - 1) ∣ p + 1 := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hu1
      have hle := Nat.le_of_dvd (Nat.succ_pos p) hdvd
      omega
  have hpow_ge : 16 ≤ 2 ^ (n - 1) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq_gt : m < (2 ^ (n - 1) - 1) * (2 ^ (n - 1) - 1) := by
    have hm_eq : m = 2 * 2 ^ (n - 1) - 1 := by
      dsimp [m, mersenne]; rw [← pow_succ']; congr 2; omega
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ (n - 1) = j + 1 := ⟨2 ^ (n - 1) - 1, by omega⟩
    rw [hm_eq, hj]
    simp only [Nat.add_sub_cancel]
    have hj15 : 15 ≤ j := by omega
    have h1 : 2 * (j + 1) ≤ j * j := by nlinarith
    omega
  have hle_sq : (2 ^ (n - 1) - 1) * (2 ^ (n - 1) - 1) ≤ p * p := Nat.mul_le_mul hge hge
  omega

private lemma dvd_lehmerV_half_of_prime {n : ℕ} (h5 : 5 ≤ n) (hn4 : n % 4 = 1)
    (hp : (mersenne n).Prime) :
    (mersenne n : ℤ) ∣ lehmerV 16 5 (2 ^ (n - 2)) := by
  let p := mersenne n
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 3 := by
    dsimp [p, mersenne]
    obtain ⟨k, hk⟩ : 4 ∣ 2 ^ n := by
      rw [show n = (n - 2) + 2 by omega, pow_add]
      exact dvd_mul_left 4 _
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hp5 : p % 5 = 1 := (mersenne_mod_five_of_mod_four (n := n)).2 hn4
  have hp2 : p ≠ 2 := by omega
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    rw [show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by norm_num) h0
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by norm_num) h0
    omega
  -- Find an element `ζ ∈ (ZMod p)ˣ` of order `5` via Cauchy's theorem.
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5dvd : 5 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨ζu, hζu⟩ := exists_prime_orderOf_dvd_card 5 h5dvd
  let ζ : ZMod p := ζu
  have hζ5 : ζ ^ 5 = 1 := by
    have : ζu ^ 5 = 1 := by rw [← hζu]; exact pow_orderOf_eq_one ζu
    simpa [ζ] using congrArg Units.val this
  have hζ1 : ζ ≠ 1 := by
    intro h
    have : ζu = 1 := Units.ext h
    rw [this, orderOf_one] at hζu
    omega
  have hζsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
      calc (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = ζ ^ 5 - 1 := by ring
        _ = 0 := by rw [hζ5, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ1)
  have hζ6 : ζ ^ 6 = ζ := by rw [pow_succ, hζ5, one_mul]
  have hζ7 : ζ ^ 7 = ζ ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, hζ5, one_mul]
  have hζ8 : ζ ^ 8 = ζ ^ 3 := by rw [show (8 : ℕ) = 5 + 3 by rfl, pow_add, hζ5, one_mul]
  let a : ZMod p := ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4
  have ha2 : a ^ 2 = 5 := by
    calc a ^ 2 = ζ ^ 2 - 2 * ζ ^ 3 - ζ ^ 4 + 4 * ζ ^ 5 - ζ ^ 6 - 2 * ζ ^ 7 + ζ ^ 8 := by
          dsimp [a]; ring
      _ = 4 - (ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by rw [hζ5, hζ6, hζ7, hζ8]; ring
      _ = 5 := by linear_combination -hζsum
  have ha_ne : a ≠ 0 := fun h => h5_ne (by rw [← ha2, h]; ring)
  have h2a_ne : 2 + a ≠ 0 := by
    intro h
    have h1 : (2 + a) * (2 - a) = -1 := by linear_combination -ha2
    rw [h, zero_mul] at h1
    have h01 : (1 : ZMod p) = 0 := by linear_combination h1
    exact one_ne_zero h01
  -- `-(5 + 2a)` is a nonzero square in `ZMod p`.
  let t : ZMod p := (1 + a) * (2 : ZMod p)⁻¹ * (ζ - ζ ^ 4)
  have ht2 : t ^ 2 = -(5 + 2 * a) := by
    have h2ζ : 2 * (ζ - ζ ^ 4) ^ 2 = -(5 + a) := by
      calc 2 * (ζ - ζ ^ 4) ^ 2 = 2 * ζ ^ 2 - 4 * ζ ^ 5 + 2 * ζ ^ 8 := by ring
        _ = 2 * ζ ^ 2 + 2 * ζ ^ 3 - 4 := by rw [hζ5, hζ8]; ring
        _ = -(5 + a) := by dsimp [a]; linear_combination hζsum
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
    apply mul_left_cancel₀ (pow_ne_zero 3 h2_ne)
    calc (2 : ZMod p) ^ 3 * t ^ 2
        = (1 + a) ^ 2 * (2 * (ζ - ζ ^ 4) ^ 2) * (2 * (2 : ZMod p)⁻¹) ^ 2 := by
          dsimp [t]; ring
      _ = (1 + a) ^ 2 * (-(5 + a)) := by rw [h2ζ, h2inv, one_pow, mul_one]
      _ = (2 : ZMod p) ^ 3 * -(5 + 2 * a) := by linear_combination -(a + 7) * ha2
  have ht_ne : t ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at ht2
    have h52 : 5 + 2 * a = 0 := by linear_combination ht2
    have hprod : 5 + 2 * a = a * (2 + a) := by linear_combination -ha2
    rw [hprod] at h52
    exact (mul_ne_zero ha_ne h2a_ne) h52
  -- Evaluate `(2 * (5 + 2a))^((p - 1) / 2) = -1` in `ZMod p`.
  have h2pow_half : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have h2n : (2 : ZMod p) ^ n = 1 := by
      have : (2 ^ n : ℕ) ≡ 1 [MOD p] := by
        rw [Nat.ModEq]
        dsimp [p, mersenne]
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
        have hlt : 1 < 2 ^ n - 1 := one_lt_mersenne.mpr (by omega)
        rw [Nat.mod_eq_of_lt hlt]
        calc 2 ^ n % (2 ^ n - 1) = ((2 ^ n - 1) + 1) % (2 ^ n - 1) := by congr 1; omega
          _ = 1 % (2 ^ n - 1) := Nat.add_mod_left _ _
          _ = 1 := Nat.mod_eq_of_lt hlt
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr this
    have hsq : ((2 : ZMod p) ^ ((n + 1) / 2)) ^ 2 = 2 := by
      rw [← pow_mul, show (n + 1) / 2 * 2 = n + 1 by omega, pow_succ, h2n, one_mul]
    have hpm : 2 * ((p - 1) / 2) = p - 1 := by omega
    calc (2 : ZMod p) ^ ((p - 1) / 2)
        = (((2 : ZMod p) ^ ((n + 1) / 2)) ^ 2) ^ ((p - 1) / 2) := by rw [hsq]
      _ = ((2 : ZMod p) ^ ((n + 1) / 2)) ^ (p - 1) := by rw [← pow_mul, hpm]
      _ = 1 := ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ h2_ne)
  have h52a_half : (5 + 2 * a) ^ ((p - 1) / 2) = -1 := by
    have hneg : (-(5 + 2 * a)) ^ ((p - 1) / 2) = 1 := by
      rw [← ht2, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ht_ne
    have hodd : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
    rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow] at hneg
    linear_combination -hneg
  have hcoeff_half : (2 * (5 + 2 * a)) ^ ((p - 1) / 2) = -1 := by
    rw [mul_pow, h2pow_half, h52a_half, one_mul]
  -- Compute `w^(p + 1)` in `GI (ZMod p)` two ways, where `w = (2 + a) + i`.
  let φ := algebraMap (ZMod p) (GI (ZMod p))
  let α : GI (ZMod p) := ⟨2, 1⟩
  let β : GI (ZMod p) := ⟨2, -1⟩
  let w : GI (ZMod p) := ⟨2 + a, 1⟩
  have hw2 : w ^ 2 = φ (2 * (2 + a)) * α := by
    ext <;> simp [w, α, φ, sq]
    · linear_combination ha2
    · ring
  have hwp : w ^ p = ⟨2 + a, -1⟩ := by
    have := gi_pow_prime p hp2 (2 + a) 1
    simpa [w, show ¬ p % 4 = 1 by omega] using this
  have hwp1_lhs : w ^ (p + 1) = φ (2 * (2 + a) * a) := by
    rw [pow_succ, hwp]
    ext
    · change (2 + a) * (2 + a) + -1 * (-1) * 1 = 2 * (2 + a) * a
      linear_combination -ha2
    · change (2 + a) * 1 + (-1) * (2 + a) + 0 * (-1) * 1 = 0
      ring
  have hp1_eq : p + 1 = 2 ^ n := by
    dsimp [p, mersenne]
    have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hwp1_rhs : w ^ (p + 1) =
      φ ((2 * (2 + a)) ^ (2 ^ (n - 1))) * α ^ (2 ^ (n - 1)) := by
    rw [hp1_eq, show 2 ^ n = 2 * 2 ^ (n - 1) by
      rw [← pow_succ']; congr 1; omega, pow_mul, hw2, mul_pow, map_pow]
  have hpow_split : 2 ^ (n - 1) = 1 + (p - 1) / 2 := by
    have : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ']; congr 1; omega
    omega
  have heq1 : φ (2 * (2 + a)) * φ a =
      φ (2 * (2 + a)) *
        (φ ((2 * (2 + a)) ^ ((p - 1) / 2)) * α ^ (2 ^ (n - 1))) := by
    calc φ (2 * (2 + a)) * φ a = φ (2 * (2 + a) * a) := (map_mul _ _ _).symm
      _ = w ^ (p + 1) := hwp1_lhs.symm
      _ = φ ((2 * (2 + a)) ^ (2 ^ (n - 1))) * α ^ (2 ^ (n - 1)) := hwp1_rhs
      _ = φ ((2 * (2 + a)) ^ (1 + (p - 1) / 2)) * α ^ (2 ^ (n - 1)) := by rw [hpow_split]
      _ = φ (2 * (2 + a)) *
            (φ ((2 * (2 + a)) ^ ((p - 1) / 2)) * α ^ (2 ^ (n - 1))) := by
          rw [pow_add, pow_one, map_mul, mul_assoc]
  have hcancel : φ a =
      φ ((2 * (2 + a)) ^ ((p - 1) / 2)) * α ^ (2 ^ (n - 1)) := by
    have h22a : 2 * (2 + a) ≠ 0 := mul_ne_zero h2_ne h2a_ne
    have hmul := congrArg (φ (2 * (2 + a))⁻¹ * ·) heq1
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ h22a, one_mul] at hmul
    exact hmul
  have hkey : φ ((5 : ZMod p) ^ (2 ^ (n - 2))) = - α ^ (2 ^ (n - 1)) := by
    have hmul := congrArg (φ (a ^ ((p - 1) / 2)) * ·) hcancel
    simp only [← mul_assoc, ← map_mul] at hmul
    have hlhs : a ^ ((p - 1) / 2) * a = (5 : ZMod p) ^ (2 ^ (n - 2)) := by
      rw [← pow_succ, show (p - 1) / 2 + 1 = 2 * 2 ^ (n - 2) by
        have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
        omega, pow_mul, ha2]
    have hrhs : a ^ ((p - 1) / 2) * (2 * (2 + a)) ^ ((p - 1) / 2) = -1 := by
      rw [← mul_pow]
      have : a * (2 * (2 + a)) = 2 * (5 + 2 * a) := by linear_combination 2 * ha2
      rw [this, hcoeff_half]
    rw [hlhs, hrhs, map_neg, map_one, neg_one_mul] at hmul
    exact hmul
  -- Multiply by `β^(2^(n-2))` and cancel `5^(2^(n-2))`.
  have hαβ : α * β = φ 5 := by ext <;> simp [φ] <;> norm_num
  have hsum0 : α ^ (2 ^ (n - 2)) + β ^ (2 ^ (n - 2)) = 0 := by
    have hmul := congrArg (· * β ^ (2 ^ (n - 2))) hkey
    have hα_split : α ^ (2 ^ (n - 1)) * β ^ (2 ^ (n - 2)) =
        α ^ (2 ^ (n - 2)) * φ ((5 : ZMod p) ^ (2 ^ (n - 2))) := by
      rw [show 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) by
        have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
        omega, pow_add, mul_assoc, ← mul_pow, hαβ, map_pow]
    rw [neg_mul, hα_split] at hmul
    have hfact : φ ((5 : ZMod p) ^ (2 ^ (n - 2))) *
        (α ^ (2 ^ (n - 2)) + β ^ (2 ^ (n - 2))) = 0 := by
      linear_combination hmul
    have h5pow_ne : (5 : ZMod p) ^ (2 ^ (n - 2)) ≠ 0 := pow_ne_zero _ h5_ne
    have hc := congrArg (φ ((5 : ZMod p) ^ (2 ^ (n - 2)))⁻¹ * ·) hfact
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ h5pow_ne, map_one, one_mul, mul_zero] at hc
    exact hc
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hgi := gi_pow_two_mul_add_conj (R := ZMod p) (2 ^ (n - 3))
  rw [show 2 * 2 ^ (n - 3) = 2 ^ (n - 2) by rw [← pow_succ']; congr 1; omega] at hgi
  have hre := congrArg QuadraticAlgebra.re (hgi.symm.trans hsum0)
  simpa using hre

end lucasLehmerSixDivFive

/-- **Lucas–Lehmer test with the rational seed $6/5$.** Let $n \ge 3$, let $M_n = 2^n - 1$, and
define $s_1 = 6 \cdot 5^{-1}$ and $s_{k+1} = s_k^2 - 2$ in $\mathbb{Z}/M_n\mathbb{Z}$. If
$n \equiv 3 \pmod 4$, then $M_n$ is prime if and only if $s_{n-1} = 0$. If $n \equiv 1 \pmod 4$,
then $M_n$ is prime if and only if $s_{n-2} = 0$.

In both cases $n$ is odd, so $5$ does not divide $M_n$ and $5^{-1}$ is the inverse of $5$
modulo $M_n$.

Source: E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer Primality
Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5, Theorem 17. -/
theorem mersenne_prime_iff_lucasLehmer_six_div_five {n : ℕ} (h3 : 3 ≤ n) :
    (n % 4 = 3 → ((mersenne n).Prime ↔
      (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[n - 2] (6 * 5⁻¹) = 0)) ∧
    (n % 4 = 1 → ((mersenne n).Prime ↔
      (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[n - 3] (6 * 5⁻¹) = 0)) := by
  constructor
  · intro hn4
    have hodd : Odd n := ⟨n / 2, by omega⟩
    have hcop5 : Nat.Coprime (mersenne n) 5 :=
      lucasLehmerSixDivFive.coprime_mersenne_five (Or.inl hn4)
    have hiff := lucasLehmerSixDivFive.dvd_lehmerV_iff_iterate_eq_zero hcop5 (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at hiff
    rw [← hiff]
    constructor
    · intro hp
      have hm4 : mersenne n % 4 = 3 := by
        dsimp [mersenne]
        obtain ⟨k, hk⟩ : 4 ∣ 2 ^ n := by
          rw [show n = (n - 2) + 2 by omega, pow_add]
          exact dvd_mul_left 4 _
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
        omega
      have hm5 : mersenne n % 5 = 2 :=
        (lucasLehmerSixDivFive.mersenne_mod_five_of_mod_four (n := n)).1 hn4
      have hm_odd : Odd (mersenne n) := ⟨mersenne n / 2, by omega⟩
      have hcop2 : Nat.Coprime 2 (mersenne n) :=
        Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
      have hDR : jacobiSym ((16 - 4 * 5) * 16) (mersenne n) = -1 := by
        have hsq : ((16 - 4 * 5) * 16 : ℤ) = -1 * (8 : ℤ) ^ 2 := by norm_num
        rw [hsq, jacobiSym.mul_left, jacobiSym.at_neg_one hm_odd, jacobiSym.pow_left,
          jacobiSym.sq_one (show Int.gcd (8 : ℤ) (mersenne n) = 1 from by
            have : Nat.Coprime 8 (mersenne n) := by
              simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using hcop2.pow_left 3
            exact_mod_cast this), mul_one]
        have hm4z : (mersenne n : ZMod 4) = 3 := by
          rw [← Nat.mod_add_div (mersenne n) 4, hm4]
          push_cast
          have h4 : (4 : ZMod 4) = 0 := by decide
          rw [h4, zero_mul, add_zero]
        rw [hm4z]
        decide
      have hQR : jacobiSym (5 * 16) (mersenne n) = -1 := by
        have hsq : (5 * 16 : ℤ) = 5 * (4 : ℤ) ^ 2 := by norm_num
        rw [hsq, jacobiSym.mul_left, jacobiSym.pow_left,
          jacobiSym.sq_one (show Int.gcd (4 : ℤ) (mersenne n) = 1 from by
            have : Nat.Coprime 4 (mersenne n) := by
              simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_left 2
            exact_mod_cast this),
          mul_one, show (5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num,
          jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num : 5 % 4 = 1) hm_odd,
          jacobiSym.mod_left]
        norm_cast
        rw [hm5, show ((2 : ℕ) : ℤ) = 2 by rfl, jacobiSym.at_two (by decide : Odd 5)]
        decide
      exact mersenne_dvd_lehmerV_of_jacobi hodd h3 hp 16 5 hDR hQR
    · intro hV
      exact mersenne_prime_of_dvd_lehmerV hodd h3 16 5 (by exact_mod_cast hcop5) hV
  · intro hn4
    have h5 : 5 ≤ n := by omega
    have hcop5 : Nat.Coprime (mersenne n) 5 :=
      lucasLehmerSixDivFive.coprime_mersenne_five (Or.inr hn4)
    have hiff := lucasLehmerSixDivFive.dvd_lehmerV_iff_iterate_eq_zero hcop5 (n - 3)
    rw [show n - 3 + 1 = n - 2 by omega] at hiff
    rw [← hiff]
    exact ⟨lucasLehmerSixDivFive.dvd_lehmerV_half_of_prime h5 hn4,
      lucasLehmerSixDivFive.mersenne_prime_of_dvd_lehmerV_half h5 hcop5⟩

/-! ### Lehmer sequences and the general test -/

/-- **Lehmer's companion sequence for $R = 2$ and $Q = -1$.** For $R = 2$ and $Q = -1$, Lehmer's
companion sequence has $\bar V_2(2, -1) = 4$, $\bar V_4(2, -1) = 14$ and
$\bar V_8(2, -1) = 194$.

These are the parameters giving the seed $4$, and $14 = 4^2 - 2$ and $194 = 14^2 - 2$, as the
doubling formula (LehmerV2n) predicts.

Source: E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer Primality
Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5, Section 2 (formula (LehmerV2n) and
the case `R = 2`, `Q = -1` after Theorem 6). -/
theorem lehmerV_two_neg_one :
    lehmerV 2 (-1) 2 = 4 ∧ lehmerV 2 (-1) 4 = 14 ∧ lehmerV 2 (-1) 8 = 194 := by
  decide

end

end MetaMathlibExt
