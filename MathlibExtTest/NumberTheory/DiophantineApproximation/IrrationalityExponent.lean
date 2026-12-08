/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import MathlibExt.NumberTheory.DiophantineApproximation.IrrationalityExponent

/-! # Tests for the irrationality exponent -/

open Filter
open scoped ENNReal Topology goldenRatio

-- The known Liouville number has infinite exponent.
private theorem liouvilleNumber_two_exponent :
    Real.irrationalityExponent (liouvilleNumber 2) = ⊤ := by
  apply top_unique
  apply ENNReal.le_of_forall_nnreal_lt
  intro r _
  simpa using LiouvilleWith.le_irrationalityExponent
    ((liouville_liouvilleNumber (m := 2) le_rfl).liouvilleWith (r : ℝ))

private theorem liouvilleNumber_two_at_ten : LiouvilleWith 10 (liouvilleNumber 2) :=
  Real.liouvilleWith_of_lt_irrationalityExponent (by simp [liouvilleNumber_two_exponent])

-- The exact rational 0 is a solution at exponent 1. Strictness excludes every other rational.
private theorem zero_approximations_at_one :
    {r : ℚ | |(0 : ℝ) - (r : ℝ)| < 1 / (r.den : ℝ) ^ (1 : ℝ)} = {0} := by
  ext r
  constructor
  · intro hr
    by_contra hne
    have hn : r.num ≠ 0 := by simpa using hne
    have hb : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hnum : (1 : ℝ) ≤ |(r.num : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    change |(0 : ℝ) - (r : ℝ)| < 1 / (r.den : ℝ) ^ (1 : ℝ) at hr
    rw [zero_sub, abs_neg, Rat.cast_def, abs_div, abs_of_pos hb, Real.rpow_one,
      div_lt_div_iff_of_pos_right hb] at hr
    exact (not_lt_of_ge hnum) hr
  · rintro (rfl : r = 0)
    norm_num

private theorem zero_exponent : Real.irrationalityExponent 0 = 1 := by
  apply le_antisymm
  · apply Real.irrationalityExponent_le_of_finite
    intro t ht
    rw [← ENNReal.ofReal_one] at ht
    have ht₁ : (1 : ℝ) ≤ t := (ENNReal.ofReal_lt_ofReal_iff
      (ENNReal.ofReal_pos.mp (zero_le.trans_lt ht))).1 ht |>.le
    refine (Set.finite_singleton (0 : ℚ)).subset ?_
    rw [← zero_approximations_at_one]
    intro r hr
    have hb : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    exact hr.trans_le (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hb ht₁))
  · simpa using (liouvilleWith_one 0).le_irrationalityExponent

private theorem zero_finite_at_one : ¬ {r : ℚ | |(0 : ℝ) - (r : ℝ)| < 1 / (r.den : ℝ) ^ (1 : ℝ)}.Infinite := by
  rw [zero_approximations_at_one]
  exact (Set.finite_singleton _).not_infinite

private theorem zero_liouvilleWith_one : LiouvilleWith 1 0 := liouvilleWith_one 0

private theorem zero_liouvilleWith_zero : LiouvilleWith 0 0 := by
  apply Real.liouvilleWith_of_lt_irrationalityExponent
  rw [zero_exponent]
  simp

private theorem zero_liouvilleWith_sup : sSup (ENNReal.ofReal '' {p : ℝ | LiouvilleWith p 0}) = 1 := by
  rw [← Real.irrationalityExponent_eq_sSup_liouvilleWith, zero_exponent]

-- Consecutive Fibonacci numbers give a concrete client of the logarithmic criterion.
private theorem goldenRatio_exponent : Real.irrationalityExponent φ = 2 := by
  let p (n : ℕ) : ℤ := (Nat.fib (n + 2) : ℤ)
  let q (n : ℕ) : ℤ := (Nat.fib (n + 1) : ℤ)
  let A (n : ℕ) : ℝ := (n + 1 : ℝ) * Real.log φ
  have hc : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : Tendsto A atTop atTop := by
    simpa only [A, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (hcast.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hc
  have hmono : ∀ᶠ n in atTop, A n ≤ A (n + 1) := by
    refine Eventually.of_forall fun n => ?_
    simp only [A, Nat.cast_add, Nat.cast_one]
    linarith
  have hq (n : ℕ) : 0 < q n := by
    change 0 < (Nat.fib (n + 1) : ℤ)
    exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos n))
  have hqr (n : ℕ) : 0 < (q n : ℝ) := by exact_mod_cast hq n
  have herr (n : ℕ) : φ - (p n : ℝ) / q n = -(ψ ^ (n + 1)) / q n := by
    rw [sub_div' (hqr n).ne', div_left_inj₀ (hqr n).ne']
    simp only [p, q, Int.cast_natCast]
    linear_combination -Real.fib_succ_sub_goldenRatio_mul_fib (n + 1)
  have hne (n : ℕ) : φ - (p n : ℝ) / q n ≠ 0 := by
    rw [herr]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ Real.goldenConj_ne_zero)) (hqr n).ne'
  have hψ : |ψ| = φ⁻¹ := by rw [abs_of_neg Real.goldenConj_neg, Real.inv_goldenRatio]
  have hlogerr (n : ℕ) : Real.log |φ - (p n : ℝ) / q n| = -A n - Real.log (q n : ℝ) := by
    rw [herr, abs_div, abs_neg, abs_pow, hψ, Real.log_div (by positivity) (abs_ne_zero.mpr (hqr n).ne'),
      abs_of_pos (hqr n), Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hψφ : |ψ / φ| < 1 := by
    rw [abs_div, abs_of_pos Real.goldenRatio_pos, div_lt_one Real.goldenRatio_pos]
    exact (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩).trans
      Real.one_lt_goldenRatio
  have hnormalized : Tendsto (fun n => (q n : ℝ) / φ ^ (n + 1)) atTop (𝓝 (1 / √5)) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hψφ).comp (tendsto_add_atTop_nat 1)
    have hform (n : ℕ) : (q n : ℝ) / φ ^ (n + 1) = (1 - (ψ / φ) ^ (n + 1)) / √5 := by
      rw [show (q n : ℝ) = (Nat.fib (n + 1) : ℝ) by simp [q], Real.coe_fib_eq]
      rw [div_right_comm, sub_div, div_self (pow_ne_zero _ Real.goldenRatio_ne_zero), div_pow ψ φ]
    simpa only [Function.comp_def, sub_zero, ← hform] using (hpow.const_sub 1).div_const (√5)
  have hlog : Tendsto (fun n => Real.log (q n : ℝ) - A n) atTop (𝓝 (Real.log (1 / √5))) := by
    refine (hnormalized.log (by positivity)).congr fun n => ?_
    rw [Real.log_div (hqr n).ne' (pow_ne_zero _ Real.goldenRatio_ne_zero), Real.log_pow]
    simp [A]
  have littleO_of_tendsto {f : ℕ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 c)) :
      f =o[atTop] A := by
    have hconst : (fun _ : ℕ => (1 : ℝ)) =o[atTop] A :=
      Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hA))
    have hbounded : f =O[atTop] (fun _ => (1 : ℝ)) := h.isBigO_one ℝ
    exact hbounded.trans_isLittleO hconst
  have hD := littleO_of_tendsto hlog
  have hE : (fun n => Real.log |φ - (p n : ℝ) / q n| + A n + A (n + 1)) =o[atTop] A := by
    apply littleO_of_tendsto
    refine (hlog.const_sub (Real.log φ)).congr fun n => ?_
    rw [hlogerr]
    simp only [A, Nat.cast_add, Nat.cast_one]
    ring
  rw [Real.irrationalityExponent_eq_limsup_of_approximation φ p q A hA hmono
    (Eventually.of_forall hq) (Eventually.of_forall hne) hD hE]
  have hratio : Tendsto (fun n => 1 + A (n + 1) / A n) atTop (𝓝 (2 : ℝ)) := by
    have hinv : Tendsto (fun n => Real.log φ * (A n)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hA).const_mul (Real.log φ)
    have hTwo : Tendsto (fun n => 2 + Real.log φ * (A n)⁻¹) atTop (𝓝 2) := by
      simpa only [add_zero] using hinv.const_add 2
    refine hTwo.congr fun n => ?_
    have hAn : 0 < A n := by dsimp [A]; positivity
    rw [show A (n + 1) = A n + Real.log φ by simp only [A, Nat.cast_add, Nat.cast_one]; ring,
      add_div, div_self hAn.ne', div_eq_mul_inv]
    ring
  simpa using (ENNReal.tendsto_ofReal hratio).limsup_eq
