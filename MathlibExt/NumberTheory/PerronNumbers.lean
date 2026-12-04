/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PisotNumber

import MathlibExt.NumberTheory.DivisorCountParity
import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Perron, Pisot, Salem and anti-Pisot numbers

The trinomial proof is adapted from the Formal-Math repository's formalization of Lenny Jones,
*Monogenic strictly-Perron polynomials* (2025), arXiv:2508.18946v1.
-/

open Polynomial

namespace MetaMathlibExt

@[expose] public section

/-- In Lind's sense, a Perron number is a real algebraic integer greater than one whose norm
strictly exceeds that of each of its other complex conjugates. -/
def IsPerronNumber (x : ℝ) : Prop :=
  IsIntegral ℤ x ∧ 1 < x ∧
    ∀ z : ℂ, aeval z (minpoly ℤ x) = 0 → z ≠ (x : ℂ) → ‖z‖ < x

/-- A Salem number is a real algebraic integer greater than one whose other complex conjugates
lie in the closed unit disk, with at least one on the unit circle. -/
def IsSalemNumber (x : ℝ) : Prop :=
  IsIntegral ℤ x ∧ 1 < x ∧
    (∀ z : ℂ, aeval z (minpoly ℤ x) = 0 → z ≠ (x : ℂ) → ‖z‖ ≤ 1) ∧
    ∃ z : ℂ, aeval z (minpoly ℤ x) = 0 ∧ z ≠ (x : ℂ) ∧ ‖z‖ = 1

/-- In the narrower terminology of Table 1 of Lenny Jones, *Monogenic strictly-Perron
polynomials* (2025), arXiv:2508.18946v1, an anti-Pisot number is a real algebraic integer
greater than one with exactly one conjugate inside the unit disk and a conjugate besides
itself outside the closed unit disk. -/
def IsAntiPisotNumber (x : ℝ) : Prop :=
  IsIntegral ℤ x ∧ 1 < x ∧
    (∃! z : ℂ, aeval z (minpoly ℤ x) = 0 ∧ ‖z‖ < 1) ∧
    ∃ z : ℂ, aeval z (minpoly ℤ x) = 0 ∧ z ≠ (x : ℂ) ∧ 1 < ‖z‖

/-- The Pisot condition expressed by evaluating the integer minimal polynomial. -/
theorem isPisotNumber_iff (x : ℝ) :
    IsPisotNumber x ↔ IsIntegral ℤ x ∧ 1 < x ∧
      ∀ z : ℂ, aeval z (minpoly ℤ x) = 0 → z ≠ (x : ℂ) → ‖z‖ < 1 := by
  unfold IsPisotNumber
  refine and_congr_right fun hint => and_congr_right fun _ => forall_congr' fun z => ?_
  rw [mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot.def, eval_map, aeval_def,
    algebraMap_int_eq]

/-- Every Pisot number is a Perron number. -/
theorem IsPisotNumber.isPerronNumber {x : ℝ} (h : IsPisotNumber x) : IsPerronNumber x := by
  rw [isPisotNumber_iff] at h
  exact ⟨h.1, h.2.1, fun z hz hzx => (h.2.2 z hz hzx).trans h.2.1⟩

/-- Every Salem number is a Perron number. -/
theorem IsSalemNumber.isPerronNumber {x : ℝ} (h : IsSalemNumber x) : IsPerronNumber x :=
  ⟨h.1, h.2.1, fun z hz hzx => (h.2.2.1 z hz hzx).trans_lt h.2.1⟩

/-- Pisot and anti-Pisot numbers are disjoint. -/
theorem IsPisotNumber.not_isAntiPisotNumber {x : ℝ} (h : IsPisotNumber x) :
    ¬ IsAntiPisotNumber x := by
  rw [isPisotNumber_iff] at h
  rintro ⟨_, _, _, z, hz, hzx, hgt⟩
  exact (h.2.2 z hz hzx).not_gt hgt

/-- Salem and anti-Pisot numbers are disjoint. -/
theorem IsSalemNumber.not_isAntiPisotNumber {x : ℝ} (h : IsSalemNumber x) :
    ¬ IsAntiPisotNumber x := by
  rintro ⟨_, _, _, z, hz, hzx, hgt⟩
  exact (h.2.2.1 z hz hzx).not_gt hgt

/-- Pisot and Salem numbers are disjoint. -/
theorem IsPisotNumber.not_isSalemNumber {x : ℝ} (h : IsPisotNumber x) : ¬ IsSalemNumber x := by
  rw [isPisotNumber_iff] at h
  rintro ⟨_, _, _, z, hz, hzx, hn⟩
  exact (h.2.2 z hz hzx).ne hn

/-- A natural number viewed in the reals is Pisot exactly when it is at least two. -/
theorem isPisotNumber_natCast_iff (n : ℕ) : IsPisotNumber (n : ℝ) ↔ 2 ≤ n := by
  rw [isPisotNumber_iff]
  refine ⟨fun h => by exact_mod_cast h.2.1, fun hn => ?_⟩
  refine ⟨isIntegral_natCast n, by exact_mod_cast hn, ?_⟩
  have hmin : minpoly ℤ (n : ℝ) = X - C (n : ℤ) := by
    simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (n : ℤ) (Int.cast_injective (α := ℝ))
  intro z hz hzn
  exact (hzn (by simpa [hmin, sub_eq_zero] using hz)).elim

private theorem minpoly_eq_of_monic_irreducible {A : Type*} [Field A] [CharZero A]
    {f : ℤ[X]} {x : A} (hm : f.Monic) (hi : Irreducible f) (hx : aeval x f = 0) : minpoly ℤ x = f := by
  have hint : IsIntegral ℤ x := ⟨f, hm, hx⟩
  have hd := minpoly.isIntegrallyClosed_dvd hint hx
  exact eq_of_monic_of_associated (minpoly.monic hint) hm
    (associated_of_dvd_dvd hd ((minpoly.irreducible hint).dvd_symm hi hd))

private theorem minpoly_complex_root_finset_card {x : ℝ} (hx : IsIntegral ℤ x) :
    ((minpoly ℤ x).aroots ℂ).toFinset.card = (minpoly ℤ x).natDegree := by
  classical
  have hm := minpoly.monic hx
  have hQ := hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ) |>.mp (minpoly.irreducible hx)
  have hs : ((minpoly ℤ x).map (algebraMap ℤ ℂ)).Separable := by
    simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using
      hQ.separable.map (f := algebraMap ℚ ℂ)
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    IsAlgClosed.card_aroots_eq_natDegree]

private theorem mem_minpoly_complex_root_finset {x : ℝ} (hx : IsIntegral ℤ x) {z : ℂ} :
    z ∈ ((minpoly ℤ x).aroots ℂ).toFinset ↔
      aeval z (minpoly ℤ x) = 0 := by
  classical
  rw [Multiset.mem_toFinset, mem_aroots, and_iff_right (minpoly.ne_zero hx)]

private theorem norm_inv_coe_real_lt_one {x : ℝ} (hx : 1 < x) : ‖((x : ℂ)⁻¹)‖ < 1 := by
  have hx0 := zero_lt_one.trans hx
  rw [norm_inv, Complex.norm_of_nonneg hx0.le]
  exact (inv_lt_one₀ hx0).mpr hx

private theorem aeval_reverse_inv_eq_zero_iff {f : ℤ[X]} {z : ℂ} (hz : z ≠ 0) :
    aeval z⁻¹ f.reverse = 0 ↔ aeval z f = 0 := by
  let := invertibleOfNonzero hz
  simpa only [aeval_def, invOf_eq_inv] using
    (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z f)

private theorem aeval_inv_of_unit_circle_root {x : ℝ} (hx : IsIntegral ℤ x) {w : ℂ}
    (hw : aeval w (minpoly ℤ x) = 0) (hw₁ : ‖w‖ = 1) {z : ℂ} (hz : z ≠ 0)
    (hr : aeval z (minpoly ℤ x) = 0) : aeval z⁻¹ (minpoly ℤ x) = 0 := by
  let f := minpoly ℤ x
  have hm : f.Monic := minpoly.monic hx
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw₁
  have hconj : aeval (starRingEnd ℂ w) f = 0 := by
    calc
      aeval (starRingEnd ℂ w) f = aeval (starRingEnd ℂ w) (f.map (algebraMap ℤ ℝ)) :=
        (aeval_map_algebraMap ℝ _ _).symm
      _ = starRingEnd ℂ (aeval w (f.map (algebraMap ℤ ℝ))) := aeval_conj _ _
      _ = 0 := by rw [aeval_map_algebraMap ℝ, hw, map_zero]
  -- The reverse polynomial shares the unit-circle root with the minimal polynomial.
  have hrev : aeval w f.reverse = 0 := by
    have h := (aeval_reverse_inv_eq_zero_iff (inv_ne_zero hw₀)).2
      (show aeval w⁻¹ f = 0 by rw [Complex.inv_eq_conj hw₁]; exact hconj)
    simpa only [inv_inv] using h
  have hmin := minpoly_eq_of_monic_irreducible hm (minpoly.irreducible hx) hw
  have hdvd : f ∣ f.reverse := by
    have hd : minpoly ℤ w ∣ f.reverse := minpoly.isIntegrallyClosed_dvd ⟨f, hm, hw⟩ hrev
    rwa [hmin] at hd
  have heq := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hm hdvd f.reverse_natDegree_le
  have hc : (algebraMap ℤ ℂ) f.reverse.leadingCoeff ≠ 0 := by
    exact fun h => hm.ne_zero (reverse_eq_zero.mp (leadingCoeff_eq_zero.mp (by simpa using h)))
  have hev := (aeval_reverse_inv_eq_zero_iff hz).2 hr
  rw [heq, map_mul, aeval_C, mul_eq_zero] at hev
  exact hev.resolve_right hc

/-- The Salem condition is equivalent to being a real algebraic integer greater than
one with even degree at least four, the inverse as a conjugate, and every conjugate
other than the number and its inverse on the unit circle. -/
theorem isSalemNumber_iff (x : ℝ) :
    IsSalemNumber x ↔ IsIntegral ℤ x ∧ 1 < x ∧
      Even (minpoly ℤ x).natDegree ∧ 4 ≤ (minpoly ℤ x).natDegree ∧
      aeval ((x : ℂ)⁻¹) (minpoly ℤ x) = 0 ∧
      ∀ z : ℂ, aeval z (minpoly ℤ x) = 0 →
        z ≠ (x : ℂ) → z ≠ (x : ℂ)⁻¹ → ‖z‖ = 1 := by
  classical
  constructor
  · rintro ⟨hi, hx, hle, w, hw, hne, hw₁⟩
    have hx₀ : (x : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hx).ne'
    have hnormx : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg (zero_lt_one.trans hx).le
    have hnorminv := norm_inv_coe_real_lt_one hx
    have hinv {z : ℂ} := aeval_inv_of_unit_circle_root (z := z) hi hw hw₁
    have hrootx : aeval (x : ℂ) (minpoly ℤ x) = 0 :=
      minpoly.aeval_algHom ℤ (IsScalarTower.toAlgHom ℤ ℝ ℂ) x
    have hxinv := hinv hx₀ hrootx
    let s := ((minpoly ℤ x).aroots ℂ).toFinset
    have hmem {z : ℂ} : z ∈ s ↔ aeval z (minpoly ℤ x) = 0 := mem_minpoly_complex_root_finset hi
    have hcard : s.card = (minpoly ℤ x).natDegree := minpoly_complex_root_finset_card hi
    have hxi : (x : ℂ) ≠ (x : ℂ)⁻¹ := fun h => by rw [← h, hnormx] at hnorminv; linarith
    have hwi : w ≠ (x : ℂ)⁻¹ := fun h => by
      rw [h] at hw₁
      exact hnorminv.ne hw₁
    have hthree : 3 ≤ s.card := by
      have hsub : ({w, (x : ℂ), (x : ℂ)⁻¹} : Finset ℂ) ⊆ s := by
        simp [Finset.insert_subset_iff, hmem, hw, hrootx, hxinv]
      simpa [Finset.card_insert_of_notMem, hne, hwi, hxi] using Finset.card_le_card hsub
    have hz_not_int {k : ℤ} : ¬ aeval (k : ℂ) (minpoly ℤ x) = 0 := by
      intro hk
      have hkmin := minpoly_eq_of_monic_irreducible (minpoly.monic hi) (minpoly.irreducible hi) hk
      have hd := congrArg natDegree hkmin
      rw [show minpoly ℤ (k : ℂ) = X - C k from
        minpoly.eq_X_sub_C_of_algebraMap_inj k (Int.cast_injective (α := ℂ)), natDegree_X_sub_C] at hd
      omega
    have hne_zero {z : ℂ} (hz : aeval z (minpoly ℤ x) = 0) : z ≠ 0 :=
      fun h => hz_not_int (k := 0) (by simpa [h] using hz)
    have heven : Even s.card := by
      apply Finset.even_card_of_involution (f := Inv.inv)
      · intro z hz
        exact hmem.mpr (hinv (hne_zero (hmem.mp hz)) (hmem.mp hz))
      · exact fun z _ => inv_inv z
      · intro z hz hf
        have hz₀ := hne_zero (hmem.mp hz)
        have hsq : z ^ 2 = 1 ^ 2 := by
          calc
            z ^ 2 = z⁻¹ * z := by rw [hf, pow_two]
            _ = 1 ^ 2 := by rw [inv_mul_cancel₀ hz₀, one_pow]
        rcases eq_or_eq_neg_of_sq_eq_sq z 1 hsq with rfl | rfl
        · exact hz_not_int (k := 1) (by simpa using hmem.mp hz)
        · exact hz_not_int (k := -1) (by simpa using hmem.mp hz)
    refine ⟨hi, hx, hcard ▸ heven, ?_, hxinv, ?_⟩
    · obtain ⟨k, hk⟩ := heven
      omega
    · intro z hz hzx hzi
      apply le_antisymm (hle z hz hzx)
      have hz₀ := hne_zero hz
      have hb := hle z⁻¹ (hinv hz₀ hz) (fun h => hzi (inv_eq_iff_eq_inv.mp h))
      rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hz₀)] at hb
      exact hb
  · rintro ⟨hi, hx, _, hdeg, _, hnorm⟩
    have hxinv := norm_inv_coe_real_lt_one hx
    refine ⟨hi, hx, ?_, ?_⟩
    · intro z hz hzx
      by_cases h : z = (x : ℂ)⁻¹
      · exact h ▸ hxinv.le
      · exact (hnorm z hz hzx h).le
    · let s := ((minpoly ℤ x).aroots ℂ).toFinset
      have hc : ({(x : ℂ), (x : ℂ)⁻¹} : Finset ℂ).card < s.card := by
        have hc : s.card = (minpoly ℤ x).natDegree := minpoly_complex_root_finset_card hi
        have hp : ({(x : ℂ), (x : ℂ)⁻¹} : Finset ℂ).card ≤ 2 := Finset.card_le_two
        exact hp.trans_lt (by omega)
      obtain ⟨z, hz, hzne⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      have hr := (mem_minpoly_complex_root_finset hi).mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzne
      exact ⟨z, hr, hzne.1, hnorm z hr hzne.1 hzne.2⟩

/-- A strictly Perron polynomial is monic and is the minimal polynomial of a Perron number
outside the Pisot, anti-Pisot, and Salem classes. -/
def IsStrictlyPerronPolynomial (f : ℤ[X]) : Prop :=
  f.Monic ∧ ∃ x : ℝ, minpoly ℤ x = f ∧ IsPerronNumber x ∧
    ¬ IsPisotNumber x ∧ ¬ IsAntiPisotNumber x ∧ ¬ IsSalemNumber x

private noncomputable abbrev perronTrinomial (n : ℕ) (a p : ℤ) : ℤ[X] :=
  Polynomial.trinomial 0 (n - 1) n (-p) (-a) 1

private lemma trinomial_eval {R : Type*} [CommRing R] (n : ℕ) (a p : ℤ) (z : R) :
    aeval z (perronTrinomial n a p) = z ^ n - (a : R) * z ^ (n - 1) - (p : R) := by
  simp [perronTrinomial, Polynomial.trinomial_def, sub_eq_add_neg, add_comm, add_left_comm]

private lemma trinomial_root_norm_gt_one (n : ℕ) (a p : ℤ) (ha : 0 ≤ a)
    (hp : a + 1 < p) (z : ℂ) (hz : aeval z (perronTrinomial n a p) = 0) :
    1 < ‖z‖ := by
  rw [trinomial_eval] at hz
  have hza : z ^ n - (a : ℂ) * z ^ (n - 1) = (p : ℂ) := sub_eq_zero.mp hz
  have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have hpR' : (a : ℝ) + 1 < (p : ℝ) := by exact_mod_cast hp
  by_contra! hnorm
  have hle : (p : ℝ) ≤ ‖z‖ ^ n + (a : ℝ) * ‖z‖ ^ (n - 1) := by
    calc
      (p : ℝ) = ‖(p : ℂ)‖ := (Complex.norm_int_of_nonneg (by omega)).symm
      _ = ‖z ^ n - (a : ℂ) * z ^ (n - 1)‖ := congrArg norm hza.symm
      _ ≤ ‖z ^ n‖ + ‖(a : ℂ) * z ^ (n - 1)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ n + (a : ℝ) * ‖z‖ ^ (n - 1) := by
        rw [norm_mul, norm_pow, norm_pow, Complex.norm_int_of_nonneg ha]
  have h₁ := pow_le_one₀ (n := n) (norm_nonneg z) hnorm
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_one₀ (n := n - 1) (norm_nonneg z) hnorm) haR
  nlinarith

private lemma positive_root_exists (n : ℕ) (a p : ℤ) (hn : 2 ≤ n) (ha : 1 ≤ a)
    (hp : 0 < p) : ∃ x : ℝ, (a : ℝ) < x ∧ aeval x (perronTrinomial n a p) = 0 := by
  let F : ℝ → ℝ := fun x ↦ x ^ n - (a : ℝ) * x ^ (n - 1) - (p : ℝ)
  have haR : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hn' : n - 1 + 1 = n := by omega
  have hFa : F a < 0 := by
    dsimp [F]
    rw [← hn', pow_succ, Nat.add_sub_cancel]
    nlinarith
  have hFb : 0 ≤ F ((a : ℝ) + p + 1) := by
    dsimp [F]
    have hpow : 1 ≤ ((a : ℝ) + p + 1) ^ (n - 1) := one_le_pow₀ (by linarith)
    rw [← hn', pow_succ, Nat.add_sub_cancel]
    nlinarith
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc (show (a : ℝ) ≤ a + p + 1 by linarith)
    (show ContinuousOn F (Set.Icc (a : ℝ) (a + p + 1)) by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (F a) (F ((a : ℝ) + p + 1)) from ⟨hFa.le, hFb⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, ?_⟩
  · intro he
    subst x
    linarith
  · simpa only [trinomial_eval, F] using hFx

private lemma trinomial_root_norm_le (n : ℕ) (a p : ℤ) (hn : 2 ≤ n) (ha : 1 ≤ a)
    (hp : 0 < p) (x : ℝ) (hx : (a : ℝ) < x)
    (hroot : aeval x (perronTrinomial n a p) = 0) (z : ℂ)
    (hz : aeval z (perronTrinomial n a p) = 0) : ‖z‖ ≤ x := by
  have hn' : n - 1 + 1 = n := by omega
  have haR : 0 ≤ (a : ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
  have hx0 : 0 < x := lt_of_le_of_lt haR hx
  rw [trinomial_eval] at hroot hz
  have heq : z ^ n = (a : ℂ) * z ^ (n - 1) + (p : ℂ) := by
    linear_combination hz
  have hle : ‖z‖ ^ n ≤ (a : ℝ) * ‖z‖ ^ (n - 1) + (p : ℝ) := by
    calc
      ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow _ _).symm
      _ = ‖(a : ℂ) * z ^ (n - 1) + (p : ℂ)‖ := congrArg norm heq
      _ ≤ ‖(a : ℂ) * z ^ (n - 1)‖ + ‖(p : ℂ)‖ := norm_add_le _ _
      _ = (a : ℝ) * ‖z‖ ^ (n - 1) + (p : ℝ) := by
        rw [norm_mul, norm_pow, Complex.norm_int_of_nonneg (by omega),
          Complex.norm_int_of_nonneg (by omega)]
  by_contra! hgt
  have hpow : x ^ (n - 1) ≤ ‖z‖ ^ (n - 1) := pow_le_pow_left₀ hx0.le hgt.le _
  have hstrict : x ^ (n - 1) * (x - a) < ‖z‖ ^ (n - 1) * (‖z‖ - a) := by
    calc
      _ < x ^ (n - 1) * (‖z‖ - a) := mul_lt_mul_of_pos_left (by linarith) (pow_pos hx0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by linarith)
  have hxn : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ, hn']
  have hzn : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by rw [← pow_succ, hn']
  rw [hxn] at hroot
  rw [hzn] at hle
  nlinarith

private lemma trinomial_root_dominant (n : ℕ) (a p : ℤ) (hn : 2 ≤ n) (ha : 1 ≤ a)
    (hp : 0 < p) (x : ℝ) (hx : (a : ℝ) < x)
    (hroot : aeval x (perronTrinomial n a p) = 0) (z : ℂ)
    (hz : aeval z (perronTrinomial n a p) = 0) (hzx : z ≠ (x : ℂ)) : ‖z‖ < x := by
  have hle := trinomial_root_norm_le n a p hn ha hp x hx hroot z hz
  refine lt_of_le_of_ne hle ?_
  intro he
  have hn' : n - 1 + 1 = n := by omega
  have haR : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hpR : 0 ≤ (p : ℝ) := by exact_mod_cast hp.le
  have hx0 : 0 < x := lt_trans haR hx
  have hpow : 0 < x ^ (n - 1) := pow_pos hx0 _
  rw [trinomial_eval] at hroot hz
  have hz' : z ^ (n - 1) * (z - (a : ℂ)) = (p : ℂ) := by
    have hzn : z ^ n = z ^ (n - 1) * z := by rw [← pow_succ, hn']
    rw [hzn] at hz
    linear_combination hz
  have hx' : x ^ (n - 1) * (x - (a : ℝ)) = (p : ℝ) := by
    have hxn : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ, hn']
    rw [hxn] at hroot
    linear_combination hroot
  have hnorm : ‖z - (a : ℂ)‖ = x - a := by
    have heq := congrArg norm hz'
    rw [norm_mul, norm_pow, he, Complex.norm_int_of_nonneg hp.le] at heq
    exact (mul_left_cancel₀ hpow.ne' (heq.trans hx'.symm))
  have hzsq := Complex.sq_norm_sub_sq_re (z - (a : ℂ))
  simp only [Complex.sub_re, Complex.intCast_re, Complex.sub_im, Complex.intCast_im, sub_zero] at hzsq
  have hsq := Complex.sq_norm_sub_sq_re z
  rw [he] at hsq
  rw [hnorm] at hzsq
  have hre : z.re = x := by nlinarith
  have him : z.im = 0 := by rw [hre] at hsq; nlinarith [sq_nonneg z.im]
  apply hzx
  apply Complex.ext
  · simpa using hre
  · simpa using him

private lemma monic_coeff_zero_norm_gt_one (f : ℤ[X]) (hf : f.Monic)
    (hd : f.natDegree ≠ 0) (hroot : ∀ z : ℂ, aeval z f = 0 → 1 < ‖z‖) :
    1 < |(f.coeff 0 : ℝ)| := by
  let F := f.map (algebraMap ℤ ℂ)
  have hF : F.Monic := hf.map _
  have hFd : F.natDegree ≠ 0 := by simpa only [F, hf.natDegree_map] using hd
  have h : ∀ z ∈ F.roots, 1 < ‖z‖ := by
    intro z hz
    apply hroot
    simpa only [F, IsRoot, eval_map_algebraMap] using (mem_roots hF.ne_zero).mp hz
  have hp : 1 < (F.roots.map (norm : ℂ → ℝ)).prod := by
    have hne := (IsAlgClosed.splits F).roots_ne_zero hFd
    simpa only [Multiset.map_const', Multiset.prod_replicate, one_pow] using
      (Multiset.prod_map_lt_prod_map (f := fun _ => (1 : ℝ)) (g := norm) hne (fun _ _ => zero_lt_one) h)
  have he := congrArg norm ((IsAlgClosed.splits F).coeff_zero_eq_prod_roots_of_monic hF)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show ‖F.roots.prod‖ = (F.roots.map (norm : ℂ → ℝ)).prod from
      map_multiset_prod (normHom.toMonoidHom : ℂ →* ℝ) F.roots] at he
  have hh : ‖F.coeff 0‖ = |(f.coeff 0 : ℝ)| := by
    simp [F, Complex.norm_intCast]
  rwa [← he, hh] at hp

private lemma trinomial_irreducible (n : ℕ) (a : ℤ) (p : ℕ) (hn : 2 ≤ n)
    (ha : 1 ≤ a) (hp : p.Prime) (hpa : a + 1 < (p : ℤ)) :
    Irreducible (perronTrinomial n a p) := by
  have h₀ : 0 < n - 1 := by omega
  have h₁ : n - 1 < n := by omega
  have hm : (perronTrinomial n a p).Monic := Polynomial.trinomial_monic h₀ h₁
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨?_, ?_⟩
  · intro he
    have hh : (perronTrinomial n a p).natDegree = n := Polynomial.trinomial_natDegree h₀ h₁ one_ne_zero
    rw [he, natDegree_one] at hh
    omega
  intro f g hf hg hfg
  by_contra! hdegs
  have hzero : f.coeff 0 * g.coeff 0 = -(p : ℤ) := by
    rw [← mul_coeff_zero, hfg]
    exact Polynomial.trinomial_trailing_coeff' h₀ h₁
  have hunit : IsUnit (f.coeff 0) ∨ IsUnit (g.coeff 0) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible.isUnit_or_isUnit hzero.symm
  have hfroot (z : ℂ) (hz : aeval z f = 0) : 1 < ‖z‖ := by
    apply trinomial_root_norm_gt_one n a p (by omega) hpa z
    rw [← hfg, map_mul, hz, zero_mul]
  have hgroot (z : ℂ) (hz : aeval z g = 0) : 1 < ‖z‖ := by
    apply trinomial_root_norm_gt_one n a p (by omega) hpa z
    rw [← hfg, map_mul, hz, mul_zero]
  rcases hunit with h | h
  · have hgt := monic_coeff_zero_norm_gt_one f hf hdegs.1 hfroot
    rcases Int.isUnit_iff.mp h with h | h <;> simp [h] at hgt
  · have hgt := monic_coeff_zero_norm_gt_one g hg hdegs.2 hgroot
    rcases Int.isUnit_iff.mp h with h | h <;> simp [h] at hgt

/-- If `n ≥ 2`, `a ≥ 1`, and `p` is a prime greater than `a + 1`, then
`X ^ n - C a * X ^ (n - 1) - C p` is strictly Perron. -/
theorem trinomial_strictlyPerron (n : ℕ) (a : ℤ) (p : ℕ) (hn : 2 ≤ n)
    (ha : 1 ≤ a) (hp : p.Prime) (hpa : a + 1 < (p : ℤ)) :
    IsStrictlyPerronPolynomial (X ^ n - C a * X ^ (n - 1) - C (p : ℤ)) := by
  have hform : X ^ n - C a * X ^ (n - 1) - C (p : ℤ) = perronTrinomial n a p := by
    simp [perronTrinomial, Polynomial.trinomial_def, sub_eq_add_neg, add_comm, add_left_comm]
  rw [hform]
  have h₀ : 0 < n - 1 := by omega
  have h₁ : n - 1 < n := by omega
  have hm : (perronTrinomial n a p).Monic := Polynomial.trinomial_monic h₀ h₁
  have hi := trinomial_irreducible n a p hn ha hp hpa
  obtain ⟨x, hx, hr⟩ := positive_root_exists n a p hn ha (by exact_mod_cast hp.pos)
  have hint : IsIntegral ℤ x := ⟨perronTrinomial n a p, hm, hr⟩
  have hmin : minpoly ℤ x = perronTrinomial n a p := minpoly_eq_of_monic_irreducible hm hi hr
  have hx1 : 1 < x := lt_of_le_of_lt (by exact_mod_cast ha) hx
  have hnorm (z : ℂ) (hz : aeval z (minpoly ℤ x) = 0) : 1 < ‖z‖ :=
    trinomial_root_norm_gt_one n a p (by omega) hpa z (hmin ▸ hz)
  have hother : ∃ z : ℂ, aeval z (minpoly ℤ x) = 0 ∧ z ≠ (x : ℂ) := by
    classical
    let s := ((minpoly ℤ x).aroots ℂ).toFinset
    have hc : s.card = n := by
      rw [show s.card = (minpoly ℤ x).natDegree from minpoly_complex_root_finset_card hint, hmin]
      exact Polynomial.trinomial_natDegree h₀ h₁ one_ne_zero
    have hlt : ({(x : ℂ)} : Finset ℂ).card < s.card := by simpa [hc] using (show 1 < n by omega)
    obtain ⟨z, hz, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨z, (mem_minpoly_complex_root_finset hint).mp hz, by simpa using hne⟩
  refine ⟨hm, x, hmin, ⟨hint, hx1, ?_⟩, ?_, ?_, ?_⟩
  · intro z hz hzx
    exact trinomial_root_dominant n a p hn ha (by exact_mod_cast hp.pos)
      x hx hr z (hmin ▸ hz) hzx
  · intro hh
    rw [isPisotNumber_iff] at hh
    obtain ⟨z, hz, hzx⟩ := hother
    exact (hnorm z hz).not_gt (hh.2.2 z hz hzx)
  · intro hh
    obtain ⟨z, ⟨hz, hzn⟩, _⟩ := hh.2.2.1
    exact (hnorm z hz).not_gt hzn
  · intro hh
    have hchar := (isSalemNumber_iff x).mp hh
    exact (norm_inv_coe_real_lt_one hx1).not_gt (hnorm _ hchar.2.2.2.2.1)

end

end MetaMathlibExt
