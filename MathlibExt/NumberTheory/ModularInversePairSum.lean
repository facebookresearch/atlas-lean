/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Sums of reduced modular inverses of a coprime pair

For coprime integers `a`, `b`, let `x` be the representative of `a⁻¹ mod b` in the range
`[1, b - 1]` (or `[b + 1, -1]` for negative `b`, with the stated conventions when `b = ±1`), and
`y` the analogous representative of `b⁻¹ mod a`. Then `a x + b y = 1 + a b`: the left side is
`≡ 1` modulo both `a` and `b`, hence modulo `a b`, and the range constraints pin it down.

## Main results

* `Int.mul_add_mul_eq_one_add_mul_of_modular_inverses`
-/

@[expose] public section

namespace Int

/-- If `gcd a b = 1` and `x`, `y` are the reduced inverses of `a` modulo `b` and of `b` modulo `a`,
then `a * x + b * y = 1 + a * b`. The representatives are those of the hypotheses: for
`b ≥ 2`, `1 ≤ x ≤ b - 1` with `a * x ≡ 1 [ZMOD b]`; for `b ≤ -2`, `b + 1 ≤ x ≤ -1`;
for `b = 1`, `x = 1` if `1 ≤ a` and `x = 0` if `a ≤ -1`; for `b = -1`, `x = 0` if
`1 ≤ a` and `x = -1` if `a ≤ -1`, and symmetrically for `y`. -/
theorem mul_add_mul_eq_one_add_mul_of_modular_inverses (a b x y : ℤ) (hcop : Int.gcd a b = 1)
    (hx :
      (2 ≤ b ∧ 1 ≤ x ∧ x ≤ b - 1 ∧ a * x ≡ 1 [ZMOD b]) ∨
      (b ≤ -2 ∧ b + 1 ≤ x ∧ x ≤ -1 ∧ a * x ≡ 1 [ZMOD b]) ∨
      (b = 1 ∧ ((1 ≤ a ∧ x = 1) ∨ (a ≤ -1 ∧ x = 0))) ∨
      (b = -1 ∧ ((1 ≤ a ∧ x = 0) ∨ (a ≤ -1 ∧ x = -1))))
    (hy :
      (2 ≤ a ∧ 1 ≤ y ∧ y ≤ a - 1 ∧ b * y ≡ 1 [ZMOD a]) ∨
      (a ≤ -2 ∧ a + 1 ≤ y ∧ y ≤ -1 ∧ b * y ≡ 1 [ZMOD a]) ∨
      (a = 1 ∧ ((1 ≤ b ∧ y = 1) ∨ (b ≤ -1 ∧ y = 0))) ∨
      (a = -1 ∧ ((1 ≤ b ∧ y = 0) ∨ (b ≤ -1 ∧ y = -1)))) :
    a * x + b * y = 1 + a * b := by
  have hcop' : IsCoprime a b := by
    rwa [Int.isCoprime_iff_gcd_eq_one]
  rcases hx with ⟨hb2, hx1, hx2, hxmod⟩ | ⟨hbn2, hx1, hx2, hxmod⟩ |
    ⟨hb1, hxa⟩ | ⟨hbn1, hxa⟩ <;>
  rcases hy with ⟨ha2, hy1, hy2, hymod⟩ | ⟨han2, hy1, hy2, hymod⟩ |
    ⟨ha1, hya⟩ | ⟨han1, hya⟩
  · have hdvd_b : (b : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (b : ℤ) ∣ (a * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨y + c, by linarith⟩
    have hdvd_a : (a : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (a : ℤ) ∣ (b * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨x + c, by linarith⟩
    have hab_dvd : (a * b : ℤ) ∣ (a * x + b * y - 1) :=
      IsCoprime.mul_dvd hcop' hdvd_a hdvd_b
    obtain ⟨k, hk⟩ := hab_dvd
    have h_pos_ab : 0 < a * b := by positivity
    have hk_pos : 0 < k := by nlinarith
    have hk_lt2 : k < 2 := by nlinarith
    interval_cases k; linarith
  · have hdvd_b : (b : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (b : ℤ) ∣ (a * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨y + c, by linarith⟩
    have hdvd_a : (a : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (a : ℤ) ∣ (b * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨x + c, by linarith⟩
    have hab_dvd : (a * b : ℤ) ∣ (a * x + b * y - 1) :=
      IsCoprime.mul_dvd hcop' hdvd_a hdvd_b
    obtain ⟨k, hk⟩ := hab_dvd
    have h_neg_ab : a * b < 0 := by nlinarith
    have hk1 : k = 1 := by nlinarith
    nlinarith
  · subst ha1
    rcases hya with ⟨_, hyv⟩ | ⟨hb_neg, hyv⟩
    · subst hyv
      have hdvd : (b : ℤ) ∣ (1 * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      have hdvd' : (b : ℤ) ∣ (x - 1) := by rwa [one_mul] at hdvd
      have hx_eq : x = 1 := by
        by_contra h
        have hx_gt : 1 < x := by omega
        have h_pos : (0 : ℤ) < x - 1 := by omega
        have h_le : b ≤ x - 1 := Int.le_of_dvd h_pos hdvd'
        linarith
      subst hx_eq; ring
    · exfalso; linarith
  · subst han1
    rcases hya with ⟨_, hyv⟩ | ⟨hb_neg, hyv⟩
    · subst hyv
      have hdvd : (b : ℤ) ∣ ((-1) * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      have hdvd' : (b : ℤ) ∣ (-x - 1) := by ring_nf at hdvd ⊢; exact hdvd
      have hx_eq : x = b - 1 := by
        have h_neg : -x - 1 < 0 := by linarith
        have h_ge_neg_b : -b ≤ -x - 1 := by linarith
        have h_pos_val : (0 : ℤ) < x + 1 := by linarith
        have hdvd_pos : (b : ℤ) ∣ (x + 1) := by
          have h := dvd_neg.mpr hdvd'
          have : -(-x - 1) = x + 1 := by ring
          rwa [this] at h
        have h_le : b ≤ x + 1 := Int.le_of_dvd h_pos_val hdvd_pos
        linarith
      linarith
    · exfalso; linarith
  · have hdvd_b : (b : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (b : ℤ) ∣ (a * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨y + c, by linarith⟩
    have hdvd_a : (a : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (a : ℤ) ∣ (b * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨x + c, by linarith⟩
    have hab_dvd : (a * b : ℤ) ∣ (a * x + b * y - 1) :=
      IsCoprime.mul_dvd hcop' hdvd_a hdvd_b
    obtain ⟨k, hk⟩ := hab_dvd
    have h_neg_ab : a * b < 0 := by nlinarith
    have hk1 : k = 1 := by nlinarith
    nlinarith
  · have hdvd_b : (b : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (b : ℤ) ∣ (a * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨y + c, by linarith⟩
    have hdvd_a : (a : ℤ) ∣ (a * x + b * y - 1) := by
      have h2 : (a : ℤ) ∣ (b * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      obtain ⟨c, hc⟩ := h2
      exact ⟨x + c, by linarith⟩
    have hab_dvd : (a * b : ℤ) ∣ (a * x + b * y - 1) :=
      IsCoprime.mul_dvd hcop' hdvd_a hdvd_b
    obtain ⟨k, hk⟩ := hab_dvd
    have h_pos_ab : 0 < a * b := by nlinarith
    have hk_pos : 0 < k := by nlinarith
    have hk_lt2 : k < 2 := by nlinarith
    interval_cases k; linarith
  · subst ha1
    rcases hya with ⟨hb_pos, hyv⟩ | ⟨_, hyv⟩
    · exfalso; linarith
    · subst hyv
      have hdvd : (b : ℤ) ∣ (1 * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      have hdvd' : (b : ℤ) ∣ (x - 1) := by rwa [one_mul] at hdvd
      have hx_eq : x = b + 1 := by
        have h_pos : (0 : ℤ) < 1 - x := by linarith
        have hdvd_neg : (-b : ℤ) ∣ (1 - x) := by
          have := neg_dvd.mpr (dvd_neg.mpr hdvd')
          simp only [neg_sub] at this
          exact this
        have h_le : -b ≤ 1 - x := Int.le_of_dvd h_pos hdvd_neg
        linarith
      linarith
  · subst han1
    rcases hya with ⟨hb_pos, hyv⟩ | ⟨_, hyv⟩
    · exfalso; linarith
    · subst hyv
      have hdvd : (b : ℤ) ∣ ((-1) * x - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hxmod)
      have hdvd' : (b : ℤ) ∣ (-x - 1) := by ring_nf at hdvd ⊢; exact hdvd
      have hx_eq : x = -1 := by
        by_contra h
        have hx_lt : x < -1 := by omega
        have h_pos : (0 : ℤ) < -x - 1 := by omega
        have hdvd_neg : (-b : ℤ) ∣ (-x - 1) := neg_dvd.mpr hdvd'
        have h_le : -b ≤ -x - 1 := Int.le_of_dvd h_pos hdvd_neg
        linarith
      linarith
  · subst hb1
    rcases hxa with ⟨_, hxv⟩ | ⟨ha_neg, hxv⟩
    · subst hxv
      have hdvd : (a : ℤ) ∣ (1 * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      have hdvd' : (a : ℤ) ∣ (y - 1) := by rwa [one_mul] at hdvd
      have hy_eq : y = 1 := by
        by_contra h
        have hy_gt : 1 < y := by omega
        have h_pos : (0 : ℤ) < y - 1 := by omega
        have h_le : a ≤ y - 1 := Int.le_of_dvd h_pos hdvd'
        linarith
      subst hy_eq; ring
    · exfalso; linarith
  · subst hb1
    rcases hxa with ⟨ha_pos, hxv⟩ | ⟨_, hxv⟩
    · exfalso; linarith
    · subst hxv
      have hdvd : (a : ℤ) ∣ (1 * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      have hdvd' : (a : ℤ) ∣ (y - 1) := by rwa [one_mul] at hdvd
      have hy_eq : y = a + 1 := by
        have h_pos : (0 : ℤ) < 1 - y := by linarith
        have hdvd_neg : (-a : ℤ) ∣ (1 - y) := by
          have := neg_dvd.mpr (dvd_neg.mpr hdvd')
          simp only [neg_sub] at this
          exact this
        have h_le : -a ≤ 1 - y := Int.le_of_dvd h_pos hdvd_neg
        linarith
      linarith
  · rcases hxa with ⟨_, hxv⟩ | ⟨_, hxv⟩ <;> rcases hya with ⟨_, hyv⟩ | ⟨_, hyv⟩ <;>
      subst hb1 <;> subst hxv <;> subst ha1 <;> subst hyv <;> omega
  · rcases hxa with ⟨_, hxv⟩ | ⟨_, hxv⟩ <;> rcases hya with ⟨_, hyv⟩ | ⟨_, hyv⟩ <;>
      subst hb1 <;> subst hxv <;> subst han1 <;> subst hyv <;> omega
  · subst hbn1
    rcases hxa with ⟨_, hxv⟩ | ⟨ha_neg, hxv⟩
    · subst hxv
      have hdvd : (a : ℤ) ∣ ((-1) * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      have hdvd' : (a : ℤ) ∣ (-y - 1) := by ring_nf at hdvd ⊢; exact hdvd
      have hy_eq : y = a - 1 := by
        have h_pos : (0 : ℤ) < y + 1 := by linarith
        have hdvd_pos : (a : ℤ) ∣ (y + 1) := by
          have h := dvd_neg.mpr hdvd'
          have : -(-y - 1) = y + 1 := by ring
          rwa [this] at h
        have h_le : a ≤ y + 1 := Int.le_of_dvd h_pos hdvd_pos
        linarith
      linarith
    · exfalso; linarith
  · subst hbn1
    rcases hxa with ⟨ha_pos, hxv⟩ | ⟨_, hxv⟩
    · exfalso; linarith
    · subst hxv
      have hdvd : (a : ℤ) ∣ ((-1) * y - 1) := (Int.modEq_iff_dvd).mp (Int.ModEq.symm hymod)
      have hdvd' : (a : ℤ) ∣ (-y - 1) := by ring_nf at hdvd ⊢; exact hdvd
      have hy_eq : y = -1 := by
        by_contra h
        have hy_lt : y < -1 := by omega
        have h_pos : (0 : ℤ) < -y - 1 := by omega
        have hdvd_neg : (-a : ℤ) ∣ (-y - 1) := neg_dvd.mpr hdvd'
        have h_le : -a ≤ -y - 1 := Int.le_of_dvd h_pos hdvd_neg
        linarith
      linarith
  · rcases hxa with ⟨_, hxv⟩ | ⟨_, hxv⟩ <;> rcases hya with ⟨_, hyv⟩ | ⟨_, hyv⟩ <;>
      subst hbn1 <;> subst hxv <;> subst ha1 <;> subst hyv <;> omega
  · rcases hxa with ⟨_, hxv⟩ | ⟨_, hxv⟩ <;> rcases hya with ⟨_, hyv⟩ | ⟨_, hyv⟩ <;>
      subst hbn1 <;> subst hxv <;> subst han1 <;> subst hyv <;> omega

end Int
