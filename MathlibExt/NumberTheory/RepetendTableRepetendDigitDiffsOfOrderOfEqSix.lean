/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RepetendTable.DigitDifference

/-!
# Digit differences for the order-six repetend table

`MetaMathlibExt.repetend_digit_diffs_of_orderOf_eq_six` gives the signed digit
differences between the rows `b₁` and `b₁ ^ 5 % n` of the order-six repetend table
for `n = t * p ^ k`, where `p` is prime with `p % 6 = 1`, `0 < k` and `t = 1 ∨ t = 2`.

Statements from R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26.
-/

namespace MetaMathlibExt

private theorem sub_sq_eq_one_of_orderOf_six_aux {p d : ℕ} (hp : p.Prime) (hpgt : 3 < p)
    (hd : 0 < d) {a : ZMod (p ^ d)} (ha : orderOf a = 6) : a - a ^ 2 = 1 := by
  let : NeZero (p ^ d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let ρ := ZMod.castHom (dvd_pow_self p hd.ne') (ZMod p)
  have unit_of_reduction (x : ZMod (p ^ d)) (hx : ρ x ≠ 0) : IsUnit x := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp hd]
    intro hdiv
    apply hx
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  have small_ne_zero {m : ℕ} (hm₀ : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 :=
    fun h => (not_le_of_gt hm) (Nat.le_of_dvd hm₀ ((ZMod.natCast_eq_zero_iff _ _).1 h))
  have h₆ : a ^ 6 = 1 := ha ▸ pow_orderOf_eq_one a
  have h₃ : a ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [ha]; decide)
  have h₂ : a ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [ha]; decide)
  have hfactor : (a ^ 3 - 1) * (a ^ 3 + 1) = 0 := by linear_combination h₆
  have hplus : a ^ 3 + 1 = 0 := by
    by_cases h : ρ (a ^ 3 + 1) = 0
    · have hminus : ρ (a ^ 3 - 1) ≠ 0 := by
        intro hm
        simp only [map_add, map_sub, map_one] at h hm
        have ht : (2 : ZMod p) = 0 := by linear_combination h - hm
        exact small_ne_zero (m := 2) (by decide) (by omega) ht
      exact (unit_of_reduction _ hminus).mul_left_cancel (by simpa only [mul_zero] using hfactor)
    · exact False.elim ((sub_ne_zero.mpr h₃)
        ((unit_of_reduction _ h).mul_right_cancel (by simpa only [zero_mul] using hfactor)))
  have hfactor' : (a + 1) * (a ^ 2 - a + 1) = 0 := by linear_combination hplus
  have hunit : IsUnit (a + 1) := by
    apply unit_of_reduction
    intro h
    have hneg : ρ a = -1 := eq_neg_of_add_eq_zero_left (by simpa only [map_add, map_one] using h)
    have hpoly : ρ (a ^ 2 - a + 1) ≠ 0 := by
      have hv : ρ (a ^ 2 - a + 1) = (3 : ZMod p) := by
        simp only [map_add, map_sub, map_pow, map_one, hneg]
        ring
      rw [hv]
      exact small_ne_zero (m := 3) (by decide) hpgt
    have ha' : a + 1 = 0 :=
      (unit_of_reduction _ hpoly).mul_right_cancel (by simpa only [zero_mul] using hfactor')
    exact h₂ (by rw [eq_neg_of_add_eq_zero_left ha']; ring)
  have hz : a ^ 2 - a + 1 = 0 :=
    hunit.mul_left_cancel (by simpa only [mul_zero] using hfactor')
  linear_combination -hz

private theorem nat_eq_of_zmod_eq {n r s : ℕ} (hr : r < n) (hs : s < n)
    (h : (r : ZMod n) = (s : ZMod n)) : r = s := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact h.eq_of_lt_of_lt hr hs

private theorem int_eq_of_zmod_eq {n r : ℕ} {X : ℤ} (hr : r < n) (hX0 : 0 ≤ X)
    (hXn : X < n) (h : (r : ZMod n) = (X : ZMod n)) : (r : ℤ) = X := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, X = (t : ℤ) := ⟨X.toNat, (Int.toNat_of_nonneg hX0).symm⟩
  rw [Int.cast_natCast] at h
  have ht : t < n := by
    have hlt : ((t : ℕ) : ℤ) < (n : ℤ) := hXn
    exact_mod_cast hlt
  have h3 : r = t := nat_eq_of_zmod_eq hr ht h
  rw [h3]

private theorem digit_diffs_aux (p k t b₁ : ℕ) {H : ℤ} (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) (hb₁ : b₁ < t * p ^ k)
    (hb : orderOf (b₁ : ZMod (t * p ^ k)) = 6)
    (hH : H = (if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ) :
      ℤ)) :
    0 < t * p ^ k ∧ (((b₁ ^ 2 % (t * p ^ k) : ℕ)) : ℤ) = (b₁ : ℤ) - 1 + H ∧
    (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (0 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (0 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) * 1 -
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) - (b₁ : ℤ) * 1 + (b₁ : ℤ) ∧
    (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (1 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (1 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) *
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) -
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) - (b₁ : ℤ) * (b₁ : ℤ) + ((b₁ : ℤ) - 1 + H) ∧
    (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (2 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (2 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) *
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) -
      ((((t * p ^ k : ℕ)) : ℤ) - 1) - (b₁ : ℤ) * ((b₁ : ℤ) - 1 + H) +
      ((((t * p ^ k : ℕ)) : ℤ) - 1) ∧
    (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (3 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (3 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) *
      ((((t * p ^ k : ℕ)) : ℤ) - 1) - ((b₁ : ℤ) - 1 + H) -
      (b₁ : ℤ) * ((((t * p ^ k : ℕ)) : ℤ) - 1) +
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) ∧
    (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (4 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (4 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) * ((b₁ : ℤ) - 1 + H) -
      (b₁ : ℤ) - (b₁ : ℤ) * ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) +
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) ∧
    (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (5 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (5 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) * (b₁ : ℤ) - 1 -
      (b₁ : ℤ) * ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) + 1 := by
  have hp7 : 7 ≤ p := by
    by_contra h
    have hlt : p < 7 := lt_of_not_ge h
    have h2 := hp.two_le
    interval_cases p <;> omega
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
  have hn : 0 < t * p ^ k := by
    rcases ht with rfl | rfl <;> positivity
  have hn1 : 1 < t * p ^ k := by
    rcases ht with rfl | rfl
    · rw [one_mul]; exact hpk1
    · have hlt := hpk1; omega
  have hfin : IsOfFinOrder (b₁ : ZMod (t * p ^ k)) := orderOf_pos_iff.mp (by rw [hb]; decide)
  have hunit : IsUnit (b₁ : ZMod (t * p ^ k)) := hfin.isUnit
  have hcop : Nat.Coprime b₁ (t * p ^ k) := (ZMod.isUnit_iff_coprime _ _).mp hunit
  have : Fact (1 < t * p ^ k) := ⟨hn1⟩
  have hb1ne : (b₁ : ZMod (t * p ^ k)) ≠ 0 := hunit.ne_zero
  have hb₁pos : 0 < b₁ := by
    by_contra h
    have hb0 : b₁ = 0 := Nat.eq_zero_of_not_pos h
    subst hb0
    simp at hb1ne
  have hb1ne1 : (b₁ : ZMod (t * p ^ k)) ≠ 1 := by
    intro hcon
    rw [hcon, orderOf_one] at hb
    norm_num at hb
  have hb₁1 : 1 < b₁ := by
    by_contra h
    have hle : b₁ ≤ 1 := le_of_not_gt h
    have h02 : b₁ = 0 ∨ b₁ = 1 := by omega
    rcases h02 with rfl | rfl
    · simp at hb1ne
    · simp at hb1ne1
  have hmin := ((orderOf_eq_iff (by decide : 0 < 6)).mp hb).2
  have hmin2 := hmin 2 (by decide) (by decide)
  have hmin3 := hmin 3 (by decide) (by decide)
  have hbig : (b₁ : ZMod (t * p ^ k)) ^ 6 = 1 := by
    rw [← hb]; exact pow_orderOf_eq_one _
  have hbig' : b₁ ^ 6 ≡ 1 [MOD t * p ^ k] := by
    have e : ((b₁ ^ 6 : ℕ) : ZMod (t * p ^ k)) = ((1 : ℕ) : ZMod (t * p ^ k)) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using hbig
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  have hρ6 : (b₁ : ZMod (p ^ k)) ^ 6 = 1 := by
    have hmod : b₁ ^ 6 ≡ 1 [MOD p ^ k] := hbig'.of_mul_left t
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using e
  have hcop_t : Nat.Coprime t (p ^ k) := by
    rcases ht with rfl | rfl
    · exact Nat.coprime_one_left _
    · have hne : (2 : ℕ) ≠ p := by
        rintro rfl; norm_num at hp6
      exact Nat.Coprime.pow_right k ((Nat.coprime_primes Nat.prime_two hp).mpr hne)
  have hodd_p : Odd p := hp.odd_of_ne_two (by rintro rfl; norm_num at hp6)
  have hodd_pk : Odd (p ^ k) := hodd_p.pow
  have hodd_of (ht2 : t = 2) : Odd b₁ := by
    subst ht2
    have h2n : (2 : ℕ) ∣ 2 * p ^ k := dvd_mul_right 2 _
    have hn2 : ¬ (2 : ℕ) ∣ b₁ := by
      intro hd
      have hgc : (2 : ℕ) ∣ Nat.gcd b₁ (2 * p ^ k) := Nat.dvd_gcd hd h2n
      have hgc1 : Nat.gcd b₁ (2 * p ^ k) = 1 := hcop
      rw [hgc1] at hgc
      norm_num at hgc
    exact Nat.not_even_iff_odd.mp (fun he => hn2 (even_iff_two_dvd.mp he))
  have hne_of (ht2 : t = 2) (_ : ¬ b₁ < p ^ k) : b₁ ≠ p ^ k := by
    intro hcon
    subst hcon
    rw [ht2] at hcop
    have hgc : (p ^ k : ℕ) ∣ Nat.gcd (p ^ k) (2 * p ^ k) :=
      Nat.dvd_gcd dvd_rfl (dvd_mul_left _ _)
    have hgc1 : Nat.gcd (p ^ k) (2 * p ^ k) = 1 := hcop
    rw [hgc1] at hgc
    have hpk01 := Nat.dvd_one.mp hgc
    omega
  have lift1 (m : ℕ) (h2 : (b₁ : ZMod (p ^ k)) ^ m = 1) :
      (b₁ : ZMod (t * p ^ k)) ^ m = 1 := by
    have hpk : b₁ ^ m ≡ 1 [MOD p ^ k] := by
      have e : ((b₁ ^ m : ℕ) : ZMod (p ^ k)) = ((1 : ℕ) : ZMod (p ^ k)) := by
        simpa only [Nat.cast_pow, Nat.cast_one] using h2
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp e
    have ht' : b₁ ^ m ≡ 1 [MOD t] := by
      rcases ht with rfl | rfl
      · exact (Nat.mod_one _).trans (Nat.mod_one _).symm
      · have hbm : Odd (b₁ ^ m) := (hodd_of rfl).pow
        exact (Nat.odd_iff.mp hbm).trans (by decide : (1 : ℕ) % 2 = 1).symm
    have hmod : b₁ ^ m ≡ 1 [MOD t * p ^ k] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop_t).mp ⟨ht', hpk⟩
    have e : ((b₁ ^ m : ℕ) : ZMod (t * p ^ k)) = ((1 : ℕ) : ZMod (t * p ^ k)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using e
  have hρ2 : (b₁ : ZMod (p ^ k)) ^ 2 ≠ 1 := fun h => hmin2 (lift1 2 h)
  have hρ3 : (b₁ : ZMod (p ^ k)) ^ 3 ≠ 1 := fun h => hmin3 (lift1 3 h)
  have hρdvd : orderOf (b₁ : ZMod (p ^ k)) ∣ 6 := orderOf_dvd_of_pow_eq_one hρ6
  have hρn2 : ¬ orderOf (b₁ : ZMod (p ^ k)) ∣ 2 :=
    fun h => hρ2 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hρn3 : ¬ orderOf (b₁ : ZMod (p ^ k)) ∣ 3 :=
    fun h => hρ3 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hρpos : 0 < orderOf (b₁ : ZMod (p ^ k)) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hρ6⟩)
  have hρord : orderOf (b₁ : ZMod (p ^ k)) = 6 := by
    have hle : orderOf (b₁ : ZMod (p ^ k)) ≤ 6 := Nat.le_of_dvd (by decide) hρdvd
    have key : ∀ d : ℕ, 0 < d → d ≤ 6 → ¬ d ∣ 2 → ¬ d ∣ 3 → d ∣ 6 → d = 6 := by
      intro d hd0 hd6 hd2 hd3 hd6'
      interval_cases d <;> omega
    exact key _ hρpos hle hρn2 hρn3 hρdvd
  have hpg : 3 < p := by omega
  have key6 : (b₁ : ZMod (p ^ k)) - (b₁ : ZMod (p ^ k)) ^ 2 = 1 :=
    sub_sq_eq_one_of_orderOf_six_aux hp hpg hk hρord
  have key : (b₁ : ZMod (t * p ^ k)) ^ 2 - (b₁ : ZMod (t * p ^ k)) + 1 =
      (((t - 1) * p ^ k : ℕ) : ZMod (t * p ^ k)) := by
    have e1 : ((b₁ ^ 2 + 1 : ℕ) : ZMod (p ^ k)) = ((b₁ : ℕ) : ZMod (p ^ k)) := by
      push_cast
      linear_combination -key6
    have m1 : b₁ ^ 2 + 1 ≡ b₁ [MOD p ^ k] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp e1
    have m0 : (t - 1) * p ^ k ≡ 0 [MOD p ^ k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have e2 : b₁ + (t - 1) * p ^ k ≡ b₁ [MOD p ^ k] := by
      have h := (Nat.ModEq.refl b₁).add m0
      simpa only [Nat.add_zero] using h
    have hmod_pk : b₁ ^ 2 + 1 ≡ b₁ + (t - 1) * p ^ k [MOD p ^ k] := m1.trans e2.symm
    have hmod_t : b₁ ^ 2 + 1 ≡ b₁ + (t - 1) * p ^ k [MOD t] := by
      rcases ht with rfl | rfl
      · exact (Nat.mod_one _).trans (Nat.mod_one _).symm
      · have h21 : (2 : ℕ) - 1 = 1 := rfl
        rw [h21, one_mul]
        have hodd_b : Odd b₁ := hodd_of rfl
        have eL : (b₁ ^ 2 + 1) % 2 = 0 := Nat.even_iff.mp (hodd_b.pow.add_one)
        have eR : (b₁ + p ^ k) % 2 = 0 := Nat.even_iff.mp (hodd_b.add_odd hodd_pk)
        exact eL.trans eR.symm
    have hmod : b₁ ^ 2 + 1 ≡ b₁ + (t - 1) * p ^ k [MOD t * p ^ k] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop_t).mp ⟨hmod_t, hmod_pk⟩
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at e
    linear_combination e
  have hHval : ((H : ℤ) : ZMod (t * p ^ k)) = ((((t - 1) * p ^ k : ℕ)) : ZMod (t * p ^ k)) := by
    rcases ht with rfl | rfl
    · rw [hH, ite_eq_left (show (1 : ℕ) = 1 from rfl), Int.cast_zero,
        show (1 : ℕ) - 1 = 0 from rfl, zero_mul, Nat.cast_zero]
    · by_cases hlt : b₁ < p ^ k
      · rw [hH, ite_eq_right (show ¬ (2 : ℕ) = 1 by decide), ite_eq_left hlt,
          Int.cast_natCast, show (2 : ℕ) - 1 = 1 from rfl, one_mul]
      · rw [hH, ite_eq_right (show ¬ (2 : ℕ) = 1 by decide), ite_eq_right hlt,
          Int.cast_neg, Int.cast_natCast, show (2 : ℕ) - 1 = 1 from rfl, one_mul]
        have hn0 : (2 : ZMod (2 * p ^ k)) * (((p ^ k : ℕ)) : ZMod (2 * p ^ k)) = 0 := by
          have h := ZMod.natCast_self (2 * p ^ k)
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
        linear_combination -hn0
  have keyH : (b₁ : ZMod (t * p ^ k)) ^ 2 - (b₁ : ZMod (t * p ^ k)) + 1 =
      ((H : ℤ) : ZMod (t * p ^ k)) := by
    rw [hHval]; exact key
  have hHH : ((H : ℤ) : ZMod (t * p ^ k)) * (1 + (b₁ : ZMod (t * p ^ k))) = 0 := by
    rw [hHval]
    rcases ht with rfl | rfl
    · rw [show (1 : ℕ) - 1 = 0 from rfl, zero_mul, Nat.cast_zero, zero_mul]
    · have h21 : (2 : ℕ) - 1 = 1 := rfl
      rw [h21, one_mul]
      have hodd_b : Odd b₁ := hodd_of rfl
      obtain ⟨c, hc⟩ := odd_one.add_odd hodd_b
      have e1 : (1 : ZMod (2 * p ^ k)) + (b₁ : ZMod (2 * p ^ k)) =
          2 * ((c : ℕ) : ZMod (2 * p ^ k)) := by
        have hcc : ((1 + b₁ : ℕ) : ZMod (2 * p ^ k)) = ((c + c : ℕ) : ZMod (2 * p ^ k)) := by
          rw [hc]
        push_cast at hcc
        linear_combination hcc
      have e2 : (p ^ k : ℕ) * (2 * c) = (2 * p ^ k : ℕ) * c := by ring
      calc ((p ^ k : ℕ) : ZMod (2 * p ^ k)) * (1 + (b₁ : ZMod (2 * p ^ k)))
          = (((p ^ k * (2 * c) : ℕ)) : ZMod (2 * p ^ k)) := by rw [e1]; push_cast; ring
        _ = ((((2 * p ^ k) * c : ℕ)) : ZMod (2 * p ^ k)) := by rw [e2]
        _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have ha3 : (b₁ : ZMod (t * p ^ k)) ^ 3 = -1 := by
    linear_combination (b₁ : ZMod (t * p ^ k)) * keyH + hHH + keyH
  have ha4 : (b₁ : ZMod (t * p ^ k)) ^ 4 = -(b₁ : ZMod (t * p ^ k)) := by
    linear_combination (b₁ : ZMod (t * p ^ k)) * ha3
  have ha5 : (b₁ : ZMod (t * p ^ k)) ^ 5 =
      1 - (b₁ : ZMod (t * p ^ k)) - ((H : ℤ) : ZMod (t * p ^ k)) := by
    linear_combination (b₁ : ZMod (t * p ^ k)) * ha4 - keyH
  have ha6 : (b₁ : ZMod (t * p ^ k)) ^ 6 = 1 := by
    rw [← hb]; exact pow_orderOf_eq_one _
  have R0 : (((b₁ ^ 0 % (t * p ^ k) : ℕ)) : ℤ) = 1 := by
    rw [pow_zero, Nat.mod_eq_of_lt hn1, Nat.cast_one]
  have R1 : (((b₁ ^ 1 % (t * p ^ k) : ℕ)) : ℤ) = (b₁ : ℤ) := by
    rw [pow_one, Nat.mod_eq_of_lt hb₁]
  have R6 : (((b₁ ^ 6 % (t * p ^ k) : ℕ)) : ℤ) = 1 := by
    have hmod : b₁ ^ 6 % (t * p ^ k) = 1 := by
      apply nat_eq_of_zmod_eq (Nat.mod_lt _ hn) hn1
      simp only [ZMod.natCast_mod, Nat.cast_pow, ha6, Nat.cast_one]
    rw [hmod]
    exact Nat.cast_one
  have R2 : (((b₁ ^ 2 % (t * p ^ k) : ℕ)) : ℤ) = (b₁ : ℤ) - 1 + H := by
    have e : ((b₁ ^ 2 % (t * p ^ k) : ℕ) : ZMod (t * p ^ k)) =
        ((((b₁ : ℤ) - 1 + H : ℤ)) : ZMod (t * p ^ k)) := by
      simp only [ZMod.natCast_mod, Nat.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_natCast,
        Int.cast_one]
      linear_combination keyH
    rcases ht with rfl | rfl
    · have hH1 : H = 0 := by rw [hH, ite_eq_left (show (1 : ℕ) = 1 from rfl)]
      rw [hH1] at e ⊢
      have hb1z : (0 : ℤ) < (b₁ : ℤ) := by exact_mod_cast hb₁pos
      have hbn : (b₁ : ℤ) < (((1 * p ^ k : ℕ)) : ℤ) := by exact_mod_cast hb₁
      refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
    · by_cases hlt : b₁ < p ^ k
      · have hH2 : H = ((p ^ k : ℕ) : ℤ) := by
          rw [hH, ite_eq_right (show ¬ (2 : ℕ) = 1 by decide), ite_eq_left hlt]
        rw [hH2] at e ⊢
        have hb1z : (0 : ℤ) < (b₁ : ℤ) := by exact_mod_cast hb₁pos
        have hltz : (b₁ : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hlt
        refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
      · have hH2 : H = -((p ^ k : ℕ) : ℤ) := by
          rw [hH, ite_eq_right (show ¬ (2 : ℕ) = 1 by decide), ite_eq_right hlt]
        rw [hH2] at e ⊢
        have hne := hne_of rfl hlt
        have h1 : p ^ k < b₁ := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
        have h1z : ((p ^ k : ℕ) : ℤ) < (b₁ : ℤ) := by exact_mod_cast h1
        have hbn : (b₁ : ℤ) < (((2 * p ^ k : ℕ)) : ℤ) := by exact_mod_cast hb₁
        refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
  have R3 : (((b₁ ^ 3 % (t * p ^ k) : ℕ)) : ℤ) = (((t * p ^ k : ℕ)) : ℤ) - 1 := by
    have e : ((b₁ ^ 3 % (t * p ^ k) : ℕ) : ZMod (t * p ^ k)) =
        (((((t * p ^ k : ℕ)) : ℤ) - 1 : ℤ) : ZMod (t * p ^ k)) := by
      simp only [ZMod.natCast_mod, Nat.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self]
      linear_combination ha3
    have hnz : (0 : ℤ) < (((t * p ^ k : ℕ)) : ℤ) := by exact_mod_cast hn
    refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
  have R4 : (((b₁ ^ 4 % (t * p ^ k) : ℕ)) : ℤ) = (((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) := by
    have e : ((b₁ ^ 4 % (t * p ^ k) : ℕ) : ZMod (t * p ^ k)) =
        (((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) : ℤ) : ZMod (t * p ^ k)) := by
      simp only [ZMod.natCast_mod, Nat.cast_pow, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self]
      linear_combination ha4
    have hb1z : (0 : ℤ) < (b₁ : ℤ) := by exact_mod_cast hb₁pos
    have hbn : (b₁ : ℤ) ≤ (((t * p ^ k : ℕ)) : ℤ) := by exact_mod_cast Nat.le_of_lt hb₁
    refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
  have R5 : (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) =
      (((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H := by
    have e : ((b₁ ^ 5 % (t * p ^ k) : ℕ) : ZMod (t * p ^ k)) =
        ((((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H : ℤ)) : ZMod (t * p ^ k)) := by
      simp only [ZMod.natCast_mod, Nat.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_natCast,
        Int.cast_one, ZMod.natCast_self]
      linear_combination ha5
    rcases ht with rfl | rfl
    · have hH1 : H = 0 := by rw [hH, ite_eq_left (show (1 : ℕ) = 1 from rfl)]
      rw [hH1] at e ⊢
      have hb1z : (1 : ℤ) < (b₁ : ℤ) := by exact_mod_cast hb₁1
      have hbn : (b₁ : ℤ) < (((1 * p ^ k : ℕ)) : ℤ) := by exact_mod_cast hb₁
      refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
    · by_cases hlt : b₁ < p ^ k
      · have hH2 : H = ((p ^ k : ℕ) : ℤ) := by
          rw [hH, ite_eq_right (show ¬ (2 : ℕ) = 1 by decide), ite_eq_left hlt]
        rw [hH2] at e ⊢
        have hb1z : (0 : ℤ) ≤ (b₁ : ℤ) := by exact_mod_cast Nat.zero_le b₁
        have hltz : (b₁ : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hlt
        refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
      · have hH2 : H = -((p ^ k : ℕ) : ℤ) := by
          rw [hH, ite_eq_right (show ¬ (2 : ℕ) = 1 by decide), ite_eq_right hlt]
        rw [hH2] at e ⊢
        have hne := hne_of rfl hlt
        have hodd_b : Odd b₁ := hodd_of rfl
        have h2ne : p ^ k + 1 ≠ b₁ := by
          intro hcon
          have heven : Even (p ^ k + 1) := hodd_pk.add_one
          rw [hcon] at heven
          exact (Nat.not_even_iff_odd.mpr hodd_b) heven
        have hge : p ^ k + 2 ≤ b₁ := by
          have h1 : p ^ k < b₁ := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
          omega
        have hgez : ((p ^ k : ℕ) : ℤ) + 2 ≤ (b₁ : ℤ) := by exact_mod_cast hge
        have hbn : (b₁ : ℤ) < (((2 * p ^ k : ℕ)) : ℤ) := by exact_mod_cast hb₁
        refine int_eq_of_zmod_eq (Nat.mod_lt _ hn) (by omega) (by omega) e
  have hstep (j : ℕ) : b₁ ^ (6 + j) % (t * p ^ k) = b₁ ^ j % (t * p ^ k) := by
    apply nat_eq_of_zmod_eq (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_mul, pow_add, ha6, one_mul]
  have hper_mul (m j : ℕ) : b₁ ^ (6 * m + j) % (t * p ^ k) = b₁ ^ j % (t * p ^ k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [show 6 * (m + 1) + j = 6 + (6 * m + j) by ring, hstep, ih]
  have P10 : (((b₁ ^ 10 % (t * p ^ k) : ℕ)) : ℤ) = (((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) := by
    rw [show (10 : ℕ) = 6 * 1 + 4 from rfl, hper_mul]; exact R4
  have P15 : (((b₁ ^ 15 % (t * p ^ k) : ℕ)) : ℤ) = (((t * p ^ k : ℕ)) : ℤ) - 1 := by
    rw [show (15 : ℕ) = 6 * 2 + 3 from rfl, hper_mul]; exact R3
  have P20 : (((b₁ ^ 20 % (t * p ^ k) : ℕ)) : ℤ) = (b₁ : ℤ) - 1 + H := by
    rw [show (20 : ℕ) = 6 * 3 + 2 from rfl, hper_mul]; exact R2
  have P25 : (((b₁ ^ 25 % (t * p ^ k) : ℕ)) : ℤ) = (b₁ : ℤ) := by
    rw [show (25 : ℕ) = 6 * 4 + 1 from rfl, hper_mul]; exact R1
  have P30 : (((b₁ ^ 30 % (t * p ^ k) : ℕ)) : ℤ) = 1 := by
    rw [show (30 : ℕ) = 6 * 5 + 0 from rfl, hper_mul]; exact R0
  have M (d e : ℕ) : (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (e + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (d + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) * (((b₁ ^ (5 * e) % (t * p ^ k) : ℕ)) : ℤ) -
      (((b₁ ^ (5 * (e + 1)) % (t * p ^ k) : ℕ)) : ℤ) - (b₁ : ℤ) *
      (((b₁ ^ d % (t * p ^ k) : ℕ)) : ℤ) + (((b₁ ^ (d + 1) % (t * p ^ k) : ℕ)) : ℤ) := by
    have h := repetend_digit_sub_eq (t * p ^ k) b₁ 1 5 d e hn hcop
    dsimp only at h
    simpa only [Nat.mul_one, Nat.one_mul, pow_one, Nat.mod_eq_of_lt hb₁] using h
  have E0 : (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (0 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (0 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) * 1 -
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) - (b₁ : ℤ) * 1 + (b₁ : ℤ) := by
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (0 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
        (((b₁ ^ (0 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) * (((b₁ ^ 0 % (t * p ^ k) : ℕ)) : ℤ) -
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) - (b₁ : ℤ) * (((b₁ ^ 0 % (t * p ^ k) : ℕ)) : ℤ) +
        (((b₁ ^ 1 % (t * p ^ k) : ℕ)) : ℤ) := M 0 0
    rw [R0, R1, R5] at h
    exact h
  have E1 : (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (1 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (1 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) *
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) -
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) - (b₁ : ℤ) * (b₁ : ℤ) + ((b₁ : ℤ) - 1 + H) := by
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (1 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
        (((b₁ ^ (1 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) * (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) -
        (((b₁ ^ 10 % (t * p ^ k) : ℕ)) : ℤ) - (b₁ : ℤ) * (((b₁ ^ 1 % (t * p ^ k) : ℕ)) : ℤ) +
        (((b₁ ^ 2 % (t * p ^ k) : ℕ)) : ℤ) := M 1 1
    rw [R5, P10, R1, R2] at h
    exact h
  have E2 : (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (2 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (2 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) *
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) -
      ((((t * p ^ k : ℕ)) : ℤ) - 1) - (b₁ : ℤ) * ((b₁ : ℤ) - 1 + H) +
      ((((t * p ^ k : ℕ)) : ℤ) - 1) := by
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (2 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
        (((b₁ ^ (2 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) * (((b₁ ^ 10 % (t * p ^ k) : ℕ)) : ℤ) -
        (((b₁ ^ 15 % (t * p ^ k) : ℕ)) : ℤ) - (b₁ : ℤ) * (((b₁ ^ 2 % (t * p ^ k) : ℕ)) : ℤ) +
        (((b₁ ^ 3 % (t * p ^ k) : ℕ)) : ℤ) := M 2 2
    rw [R5, P10, P15, R2, R3] at h
    exact h
  have E3 : (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (3 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (3 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) *
      ((((t * p ^ k : ℕ)) : ℤ) - 1) - ((b₁ : ℤ) - 1 + H) -
      (b₁ : ℤ) * ((((t * p ^ k : ℕ)) : ℤ) - 1) +
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) := by
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (3 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
        (((b₁ ^ (3 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) * (((b₁ ^ 15 % (t * p ^ k) : ℕ)) : ℤ) -
        (((b₁ ^ 20 % (t * p ^ k) : ℕ)) : ℤ) - (b₁ : ℤ) * (((b₁ ^ 3 % (t * p ^ k) : ℕ)) : ℤ) +
        (((b₁ ^ 4 % (t * p ^ k) : ℕ)) : ℤ) := M 3 3
    rw [R5, P15, P20, R3, R4] at h
    exact h
  have E4 : (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (4 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (4 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) * ((b₁ : ℤ) - 1 + H) -
      (b₁ : ℤ) - (b₁ : ℤ) * ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ)) +
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) := by
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (4 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
        (((b₁ ^ (4 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) * (((b₁ ^ 20 % (t * p ^ k) : ℕ)) : ℤ) -
        (((b₁ ^ 25 % (t * p ^ k) : ℕ)) : ℤ) - (b₁ : ℤ) * (((b₁ ^ 4 % (t * p ^ k) : ℕ)) : ℤ) +
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) := M 4 4
    rw [R5, P20, P25, R4] at h
    exact h
  have E5 : (((t * p ^ k : ℕ)) : ℤ) *
      (((((b₁ ^ 5 % (t * p ^ k)) ^ (5 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
      (((b₁ ^ (5 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
      ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) * (b₁ : ℤ) - 1 -
      (b₁ : ℤ) * ((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) + 1 - H) + 1 := by
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (5 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) : ℕ)) : ℤ) -
        (((b₁ ^ (5 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) * (((b₁ ^ 25 % (t * p ^ k) : ℕ)) : ℤ) -
        (((b₁ ^ 30 % (t * p ^ k) : ℕ)) : ℤ) - (b₁ : ℤ) * (((b₁ ^ 5 % (t * p ^ k) : ℕ)) : ℤ) +
        (((b₁ ^ 6 % (t * p ^ k) : ℕ)) : ℤ) := M 5 5
    rw [R5, P25, P30, R6] at h
    exact h
  exact ⟨hn, R2, E0, E1, E2, E3, E4, E5⟩

@[expose] public section

/-- **Digit differences between the rows $b_1$ and $b_1^5$ of the order-$6$ table.** Let
$p \equiv 1 \pmod 6$ be prime, $k \ge 1$, $t \in \{1, 2\}$ and $n = t p^k$, and let $b_1 < n$
have multiplicative order $6$ modulo $n$. Put $H = 0$ if $t = 1$, $H = p^k$ if $t = 2$ and
$b_1 < p^k$, and $H = -p^k$ if $t = 2$ and $b_1 \ge p^k$. Let $b_5 = b_1^5 \bmod n$ and, for
$i \ge 0$, $D_i = r_i(b_5) - r_i(b_1)$, where $r_i(c) = \lfloor c^{i+1}/n \rfloor \bmod c$. Then
$D_0 = D_5 = 0$, $D_2 = n - b_1 - (b_1^2 \bmod n) = 1 - 2 b_1 + n - H$,
$n D_1 = (n - H) D_2$, $D_3 = D_2$ and $n D_4 = H D_2$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 36 (`integers-2025-A26-lem-36`). -/
public theorem repetend_digit_diffs_of_orderOf_eq_six (p k t b₁ : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) (hb₁ : b₁ < t * p ^ k)
    (hb : orderOf (b₁ : ZMod (t * p ^ k)) = 6) :
    let n := t * p ^ k
    let H : ℤ := if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
    let b₅ := b₁ ^ 5 % n
    let D : ℕ → ℤ := fun i => ((b₅ ^ (i + 1) / n % b₅ : ℕ) : ℤ) - (b₁ ^ (i + 1) / n % b₁ : ℕ)
    D 0 = 0 ∧ D 5 = 0 ∧ D 2 = n - b₁ - (b₁ ^ 2 % n : ℕ) ∧ D 2 = 1 - 2 * b₁ + n - H ∧
      n * D 1 = (n - H) * D 2 ∧ D 3 = D 2 ∧ n * D 4 = H * D 2
    := by
  dsimp only
  obtain ⟨hn, R2, E0, E1, E2, E3, E4, E5⟩ := digit_diffs_aux p k t b₁ hp hp6 hk ht hb₁ hb rfl
  have hn0 : (((t * p ^ k : ℕ)) : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hD2 : ((((b₁ ^ 5 % (t * p ^ k)) ^ (2 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) :
      ℕ)) : ℤ) - (((b₁ ^ (2 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ) =
      1 - 2 * (b₁ : ℤ) + (((t * p ^ k : ℕ)) : ℤ) -
      (if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ) : ℤ) := by
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (2 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) :
          ℕ)) : ℤ) - (((b₁ ^ (2 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((t * p ^ k : ℕ)) : ℤ) * (1 - 2 * (b₁ : ℤ) + (((t * p ^ k : ℕ)) : ℤ) -
        (if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ) :
          ℤ)) := by
      linear_combination E2
    exact mul_left_cancel₀ hn0 h
  have hD2a : ((((b₁ ^ 5 % (t * p ^ k)) ^ (2 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) :
      ℕ)) : ℤ) - (((b₁ ^ (2 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ) =
      (((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) - (((b₁ ^ 2 % (t * p ^ k) : ℕ)) : ℤ) := by
    rw [R2]
    have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (2 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) :
          ℕ)) : ℤ) - (((b₁ ^ (2 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((t * p ^ k : ℕ)) : ℤ) * (((((t * p ^ k : ℕ)) : ℤ) - (b₁ : ℤ) -
        ((b₁ : ℤ) - 1 + (if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else
        -((p ^ k : ℕ) : ℤ) : ℤ)))) := by
      linear_combination E2
    exact mul_left_cancel₀ hn0 h
  refine ⟨?_, ?_, hD2a, hD2, ?_, ?_, ?_⟩
  · have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (0 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) :
          ℕ)) : ℤ) - (((b₁ ^ (0 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((t * p ^ k : ℕ)) : ℤ) * 0 := by
      linear_combination E0
    exact mul_left_cancel₀ hn0 h
  · have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (5 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) :
          ℕ)) : ℤ) - (((b₁ ^ (5 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((t * p ^ k : ℕ)) : ℤ) * 0 := by
      linear_combination E5
    exact mul_left_cancel₀ hn0 h
  · rw [hD2]
    linear_combination E1
  · have h : (((t * p ^ k : ℕ)) : ℤ) *
        (((((b₁ ^ 5 % (t * p ^ k)) ^ (3 + 1) / (t * p ^ k) % (b₁ ^ 5 % (t * p ^ k)) :
          ℕ)) : ℤ) - (((b₁ ^ (3 + 1) / (t * p ^ k) % b₁ : ℕ)) : ℤ)) =
        (((t * p ^ k : ℕ)) : ℤ) * (1 - 2 * (b₁ : ℤ) + (((t * p ^ k : ℕ)) : ℤ) -
        (if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ) :
          ℤ)) := by
      linear_combination E3
    have h3 := mul_left_cancel₀ hn0 h
    rw [h3, hD2]
  · rw [hD2]
    linear_combination E4

end

end MetaMathlibExt
