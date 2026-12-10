/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ReciprocalSineSum

/-
The correlation and reciprocal-sine portions of this file are adapted from
`MathlibExt/NumberTheory/ReciprocalSineSum.lean` in
https://github.com/facebookresearch/atlas-lean at revision
3730807518511d988db8fcc8af4fc7c7e345b3f5.
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
Licensed under that repository's LICENSE: Apache License, Version 2.0, with its
restriction on use to train, fine-tune, distill, evaluate, or otherwise develop ML models.
-/

/-!
# Incomplete quadratic exponential sums of medium length

For a prime `p`, integers `a`, `b`, `c` with `p ∤ a`, and `√p < B < p / 2`,
we prove Cochrane's strict bound with constant `16.6`. A generalized correlation estimate
bounds the square of the sum by two reciprocal-sine estimates, retaining the terminal term.
Rational bounds for the logarithm and the Euler–Mascheroni constant compare these estimates
with the desired bound; the comparison separates two length ranges and small primes.

The correlation estimates and `sharpened_quadratic_bound` adapt the proof of
`MetaMathlibExt.norm_sq_incomplete_quadratic_sum_le` in
`MathlibExt.NumberTheory.ReciprocalSineSum`. The reciprocal-sine summation step differs only
by retaining the terminal `h = B` contribution, which gives the extra `- 2` needed for the
comparison with `16.6` for small primes.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.2 (`integers-2025-A48-thm-1-2`).
-/

namespace MetaMathlibExt

open Complex Finset
open scoped ComplexConjugate

private lemma log_166 : (2.809 : ℝ) < Real.log 16.6 := by
  have h2 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  have hr := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 75)
  have he : Real.log (16.6 : ℝ) = Real.log 3 + Real.log 5 + Real.log (83 / 75) := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
      ← Real.log_mul (by norm_num : (3 * 5 : ℝ) ≠ 0) (by norm_num : (83 / 75 : ℝ) ≠ 0)]
    norm_num
  rw [he]
  norm_num at hr
  linarith

private lemma remainder_bound (p B : ℝ) (hp : 45 ≤ p) (hB : 0 ≤ B)
    (hBp : B ≤ (17 / 125) * p + 3 / 5) :
    2 * p * B * (B + 1) / (p ^ 2 - B ^ 2) ≤ p / 25 + 7 / 10 := by
  let C : ℝ := (17 / 125) * p + 3 / 5
  have hC : B ≤ C := hBp
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hB2 : B ^ 2 ≤ C ^ 2 := by nlinarith
  have hCC : C < p := by dsimp [C]; linarith
  have hd : 0 < p ^ 2 - B ^ 2 := by nlinarith
  have hprod : B * (B + 1) ≤ C * (C + 1) := by nlinarith
  have hcert : 2 * p * C * (C + 1) ≤ (p / 25 + 7 / 10) * (p ^ 2 - C ^ 2) := by
    dsimp [C]
    nlinarith [sq_nonneg (p - 45), pow_nonneg (by linarith : 0 ≤ p - 45) 3]
  apply (div_le_iff₀ hd).2
  calc
    2 * p * B * (B + 1) ≤ 2 * p * (C * (C + 1)) := by nlinarith
    _ ≤ (p / 25 + 7 / 10) * (p ^ 2 - C ^ 2) := by simpa only [mul_assoc] using hcert
    _ ≤ (p / 25 + 7 / 10) * (p ^ 2 - B ^ 2) := by nlinarith

private lemma gamma_upper : Real.eulerMascheroniConstant < (0.58112 : ℝ) := by
  have hh : (harmonic 128 : ℝ) ≤ 5.4331471 := by
    have hc : harmonic 128 ≤ (54331471 / 10000000 : ℚ) := by decide +kernel
    have hcast : (harmonic 128 : ℝ) ≤ ((54331471 / 10000000 : ℚ) : ℝ) := by exact_mod_cast hc
    norm_num at hcast ⊢
  have hl : (4.8520302621 : ℝ) < Real.log 128 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_two_gt_d9]
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
  simp only [Real.eulerMascheroniSeq', ite_false, Nat.cast_ofNat, OfNat.ofNat_ne_zero] at hg
  linarith

private lemma logarithm_chord (r : ℝ) (hr0 : 17 / 125 ≤ r) (hr1 : r ≤ 1 / 2) :
    (0.814 : ℝ) + (651 / 182) * (r - 17 / 125) < Real.log (16.6 * r) := by
  have h0 : (0.8141 : ℝ) < Real.log 2.2576 := by
    have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 161 / 1250)
    have he : Real.log (2.2576 : ℝ) = Real.log 2 + Real.log (1 + 161 / 1250) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (1 + 161 / 1250 : ℝ) ≠ 0)]
      norm_num
    rw [he]
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have h1 : (2.1161 : ℝ) < Real.log 8.3 := by
    have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 80)
    have he : Real.log (8.3 : ℝ) = 3 * Real.log 2 + Real.log (1 + 3 / 80) := by
      have hl : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by simp
      rw [← hl, ← Real.log_mul (by norm_num : ((2 : ℝ) ^ 3) ≠ 0)
        (by norm_num : (1 + 3 / 80 : ℝ) ≠ 0)]
      norm_num
    rw [he]
    norm_num at h
    linarith [Real.log_two_gt_d9]
  let t : ℝ := (r - 17 / 125) / (91 / 250)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 91 / 250)]; linarith
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (by norm_num : (2.2576 : ℝ) ∈ Set.Ioi 0) (by norm_num : (8.3 : ℝ) ∈ Set.Ioi 0)
    (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul] at hc
  have he : (1 - t) * 2.2576 + t * 8.3 = 16.6 * r := by dsimp [t]; ring
  rw [he] at hc
  calc
    _ < (1 - t) * 0.8141 + t * 2.1161 := by dsimp [t]; linarith
    _ ≤ (1 - t) * Real.log 2.2576 + t * Real.log 8.3 := by gcongr
    _ ≤ _ := hc

private lemma reciprocal_chords (r : ℝ) (hr0 : 17 / 125 ≤ r) (hr1 : r ≤ 1 / 2) :
    r ^ 2 / (1 - r ^ 2) ≤ (-1513 / 15336) + (6625 / 7668) * r ∧
      r / (1 - r ^ 2) ≤ (-901 / 15336) + (11125 / 7668) * r := by
  have hd : 0 < 1 - r ^ 2 := by nlinarith
  have hprod : 0 ≤ (r - 17 / 125) * (1 / 2 - r) := mul_nonneg (by linarith) (by linarith)
  constructor
  · rw [div_le_iff₀ hd]
    have hh := mul_nonneg hprod (show 0 ≤ (6625 / 7668 : ℝ) * r + 11125 / 7668 by positivity)
    nlinarith
  · rw [div_le_iff₀ hd]
    have hh := mul_nonneg hprod (show 0 ≤ (11125 / 7668 : ℝ) * r + 6625 / 7668 by positivity)
    nlinarith

private lemma first_numerical_bound (p B : ℝ) (hp : 45 ≤ p) (hB : 0 < B)
    (hBp : B ≤ (17 / 125) * p + 3 / 5) :
    2 * p / Real.pi * Real.log (B ^ 2 / p) + 1.366 * p + 3 * B +
        2 * p * B * (B + 1) / (Real.pi * (p ^ 2 - B ^ 2)) - 2 <
      (2 / Real.pi) * p * Real.log (16.6 * B ^ 2 / p) := by
  have hp0 : 0 < p := by linarith
  have hr := remainder_bound p B hp hB.le hBp
  have hl : Real.log (16.6 * B ^ 2 / p) = Real.log 16.6 + Real.log (B ^ 2 / p) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num : (16.6 : ℝ) ≠ 0) (by positivity)]
  have hnum : 1.366 * Real.pi * p + 3 * Real.pi * B +
      2 * p * B * (B + 1) / (p ^ 2 - B ^ 2) - 2 * Real.pi < 2 * p * Real.log 16.6 := by
    have h1 := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le (show 0 ≤ 1.366 * p + 3 * B by positivity)
    have h2 := mul_lt_mul_of_pos_left log_166 (by positivity : 0 < 2 * p)
    nlinarith [Real.pi_gt_d4]
  rw [hl]
  have he :
      (2 * p / Real.pi * Real.log (B ^ 2 / p) + 1.366 * p + 3 * B +
        2 * p * B * (B + 1) / (Real.pi * (p ^ 2 - B ^ 2)) - 2) * Real.pi =
      2 * p * Real.log (B ^ 2 / p) + 1.366 * Real.pi * p + 3 * Real.pi * B +
        2 * p * B * (B + 1) / (p ^ 2 - B ^ 2) - 2 * Real.pi := by
    field_simp
  apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
  rw [he]
  have heR : (2 / Real.pi * p * (Real.log 16.6 + Real.log (B ^ 2 / p))) * Real.pi =
      2 * p * Real.log 16.6 + 2 * p * Real.log (B ^ 2 / p) := by field_simp
  rw [heR]
  linarith only [hnum]

private lemma second_numerical_bound (p B : ℝ) (hp : 7 ≤ p) (hB : 0 < B)
    (hBp : B < p / 2) (hSplit : (17 / 125) * p + 3 / 5 ≤ B)
    (hExtra : 45 ≤ p ∨ (17 / 125) * p + 4 / 5 ≤ B) :
    2 * p / Real.pi * Real.log B + 0.370 * p + B + p / (Real.pi * B) +
        2 * p * B * (B + 1) / (Real.pi * (p ^ 2 - B ^ 2)) - 2 <
      (2 / Real.pi) * p * Real.log (16.6 * B ^ 2 / p) := by
  have hp0 : 0 < p := by linarith
  let r : ℝ := B / p
  have heB : p * r = B := by dsimp [r]; field_simp
  have hr0 : 17 / 125 ≤ r := by dsimp [r]; rw [le_div_iff₀ hp0]; linarith
  have hr1 : r ≤ 1 / 2 := by dsimp [r]; rw [div_le_iff₀ hp0]; linarith
  have hrp : 0 < r := by dsimp [r]; positivity
  have hch := reciprocal_chords r hr0 hr1
  have hl := logarithm_chord r hr0 hr1
  have hinv : p / B ≤ 125 / 17 := by rw [div_le_iff₀ hB]; nlinarith
  have hden : 0 < p ^ 2 - B ^ 2 := by nlinarith
  have hR : 2 * p * B * (B + 1) / (p ^ 2 - B ^ 2) =
      2 * p * (r ^ 2 / (1 - r ^ 2)) + 2 * (r / (1 - r ^ 2)) := by
    dsimp [r]
    field_simp
  have hRb : 2 * p * B * (B + 1) / (p ^ 2 - B ^ 2) ≤
      2 * p * ((-1513 / 15336) + (6625 / 7668) * r) +
        2 * ((-901 / 15336) + (11125 / 7668) * r) := by
    rw [hR]
    exact add_le_add (mul_le_mul_of_nonneg_left hch.1 (by positivity))
      (mul_le_mul_of_nonneg_left hch.2 (by norm_num))
  have hc : 0 ≤ ((2 * (651 / 182) - 3.1416 - 2 * (6625 / 7668)) * p -
      2 * (11125 / 7668) : ℝ) := by linarith
  have hs : 0 ≤ p * r - (17 / 125) * p - 3 / 5 := by rw [heB]; linarith
  have hh := mul_nonneg hs hc
  have hpoly :
      0.370 * 3.1416 * p + 3.1416 * p * r + 125 / 17 +
        2 * p * ((-1513 / 15336) + (6625 / 7668) * r) +
        2 * ((-901 / 15336) + (11125 / 7668) * r) - 6.283 <
      2 * p * (0.814 + (651 / 182) * (r - 17 / 125)) := by
    rcases hExtra with hp45 | hExtra
    · nlinarith [mul_nonneg hp0.le (show 0 ≤ p - 45 by linarith)]
    · have hs8 : 0 ≤ p * r - (17 / 125) * p - 4 / 5 := by rw [heB]; linarith
      have hh8 := mul_nonneg hs8 hc
      nlinarith [mul_nonneg hp0.le (show 0 ≤ p - 7 by linarith)]
  have hnum : 0.370 * Real.pi * p + Real.pi * B + p / B +
      2 * p * B * (B + 1) / (p ^ 2 - B ^ 2) - 2 * Real.pi <
      2 * p * Real.log (16.6 * r) := by
    have h1 := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le (show 0 ≤ 0.370 * p + B by positivity)
    have h2 := mul_lt_mul_of_pos_left hl (by positivity : 0 < 2 * p)
    nlinarith [Real.pi_gt_d4]
  have hlog : Real.log (16.6 * B ^ 2 / p) = Real.log B + Real.log (16.6 * r) := by
    rw [← Real.log_mul hB.ne' (by positivity : (16.6 * r) ≠ 0)]
    congr 1
    dsimp [r]
    ring
  rw [hlog]
  apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
  have heL :
      (2 * p / Real.pi * Real.log B + 0.370 * p + B + p / (Real.pi * B) +
        2 * p * B * (B + 1) / (Real.pi * (p ^ 2 - B ^ 2)) - 2) * Real.pi =
      2 * p * Real.log B + 0.370 * Real.pi * p + Real.pi * B + p / B +
        2 * p * B * (B + 1) / (p ^ 2 - B ^ 2) - 2 * Real.pi := by field_simp
  have heR : ((2 / Real.pi) * p * (Real.log B + Real.log (16.6 * r))) * Real.pi =
      2 * p * Real.log B + 2 * p * Real.log (16.6 * r) := by field_simp
  rw [heL, heR]
  linarith only [hnum]

private lemma square_sum (u : ℕ → ℂ) (n : ℕ) :
    ‖∑ x ∈ range n, u x‖ ^ 2 = (∑ x ∈ range n, ‖u x‖ ^ 2) +
      2 * ∑ x ∈ range n, (∑ y ∈ range x, u x * conj (u y)).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ih,
      sum_range_succ, sum_range_succ]
    have hc : (u n * conj (∑ x ∈ range n, u x)).re =
        (∑ x ∈ range n, u n * conj (u x)).re := by
      simp only [map_sum, mul_sum]
    have hs : ((∑ x ∈ range n, u x) * conj (u n)).re =
        (u n * conj (∑ x ∈ range n, u x)).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hs, hc]
    ring

private lemma correlation_bound (u : ℕ → ℂ) (n : ℕ) :
    ‖∑ x ∈ range n, u x‖ ^ 2 ≤ (∑ x ∈ range n, ‖u x‖ ^ 2) +
      2 * ∑ h ∈ Ico 1 n, ‖∑ y ∈ range (n - h), u (y + h) * conj (u y)‖ := by
  rw [square_sum]
  have he : (∑ x ∈ range n, ∑ y ∈ range x, u x * conj (u y)) =
      ∑ h ∈ Ico 1 n, ∑ y ∈ range (n - h), u (y + h) * conj (u y) := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun v ↦ ⟨v.1 - v.2, v.2⟩)
      (fun v ↦ ⟨v.2 + v.1, v.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [mem_sigma, mem_range, mem_Ico] at h ⊢
      omega
    · rintro ⟨h, y⟩ hy
      simp only [mem_sigma, mem_range, mem_Ico] at hy ⊢
      omega
    · rintro ⟨x, y⟩ h
      simp only [mem_sigma, mem_range] at h
      change (⟨y + (x - y), y⟩ : Σ _ : ℕ, ℕ) = ⟨x, y⟩
      rw [Nat.add_sub_of_le (by omega : y ≤ x)]
    · rintro ⟨h, y⟩ _
      simp
    · rintro ⟨x, y⟩ h
      simp only [mem_sigma, mem_range] at h
      rw [Nat.add_sub_of_le (by omega : y ≤ x)]
  have hr : (∑ x ∈ range n, (∑ y ∈ range x, u x * conj (u y)).re) =
      ∑ h ∈ Ico 1 n, (∑ y ∈ range (n - h), u (y + h) * conj (u y)).re := by
    simpa only [← Complex.reCLM_apply, ← map_sum] using congrArg Complex.re he
  rw [hr]
  gcongr with h hh
  exact Complex.re_le_norm _

private lemma geometric_bound (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) (m : ℕ) :
    ‖∑ x ∈ range m, z ^ x‖ ≤ min (m : ℝ) (2 / ‖z - 1‖) := by
  apply le_min
  · simpa only [norm_pow, hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      using norm_sum_le (range m) (fun x ↦ z ^ x)
  · have hh := congrArg (fun w : ℂ ↦ ‖w‖) (geom_sum_mul z m)
    rw [norm_mul] at hh
    have hle := norm_sub_le (z ^ m) (1 : ℂ)
    simp only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] at hle
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr (hh.trans_le hle)

private lemma real_quadratic_bound (p B : ℕ) (a b c : ℝ)
    (hsin : ∀ h ∈ Ico 1 B, Real.sin (2 * Real.pi * a * h / p) ≠ 0) :
    ‖∑ x ∈ range B,
      exp (I * ((2 * Real.pi * (a * ((x : ℝ) + 1) ^ 2 + b * ((x : ℝ) + 1) + c) / p : ℝ) : ℂ))‖ ^ 2 ≤
      (B : ℝ) + 2 * ∑ h ∈ Ico 1 B,
        min ((B - h : ℕ) : ℝ) (1 / |Real.sin (2 * Real.pi * a * h / p)|) := by
  let A (x : ℕ) : ℝ := 2 * Real.pi * (a * ((x : ℝ) + 1) ^ 2 + b * ((x : ℝ) + 1) + c) / p
  let u (x : ℕ) := exp (I * (A x : ℂ))
  have hu (x : ℕ) : ‖u x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hb := correlation_bound u B
  simp only [hu, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hb
  apply hb.trans
  gcongr with h hh
  let θ : ℝ := 4 * Real.pi * a * h / p
  let α : ℝ := 2 * Real.pi * (a * (h : ℝ) ^ 2 + 2 * a * h + b * h) / p
  let z := exp (I * (θ : ℂ))
  have hhalf : θ / 2 = 2 * Real.pi * a * h / p := by dsimp [θ]; ring
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hc : ‖z - 1‖ = 2 * |Real.sin (2 * Real.pi * a * h / p)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hhalf]
  have hne : z ≠ 1 := by
    intro he
    rw [he, sub_self, norm_zero] at hc
    have hp := abs_pos.mpr (hsin h hh)
    linarith
  have hp (x : ℕ) : u (x + h) * conj (u x) = exp (I * (α : ℂ)) * z ^ x := by
    dsimp only [u, z]
    simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    dsimp only [A, α, θ]
    push_cast
    ring
  simp_rw [hp, ← mul_sum]
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hg := geometric_bound z hz hne (B - h)
  simpa only [hc, div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)] using hg

private lemma log_pi_upper : Real.log Real.pi < 1.145 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.145) 10
  have hs : (3.1416 : ℝ) < ∑ i ∈ range 10, (1.145 : ℝ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact (Real.log_lt_iff_lt_exp Real.pi_pos).mpr (Real.pi_lt_d4.trans (hs.trans_le h))

/- Adapts the proof of `MetaMathlibExt.norm_sq_incomplete_quadratic_sum_le` in
`MathlibExt.NumberTheory.ReciprocalSineSum`. The reciprocal-sine summation step differs only
by retaining the terminal `h = B` contribution, giving the extra `- 2` needed for the
comparison with `16.6` for small primes. -/
private lemma sharpened_quadratic_bound (p : ℕ) (hp : p.Prime) (a b c : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (B : ℕ) (hB₁ : Real.sqrt p < B) (hB₂ : (B : ℝ) < p / 2) :
    ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p)‖ ^ 2 ≤
      min (2 * p / Real.pi * Real.log ((B : ℝ) ^ 2 / p) + 1.366 * p + 3 * B +
            2 * p * B * (B + 1) / (Real.pi * ((p : ℝ) ^ 2 - (B : ℝ) ^ 2)) - 2)
        (2 * p / Real.pi * Real.log B + 0.370 * p + B + p / (Real.pi * B) +
            2 * p * B * (B + 1) / (Real.pi * ((p : ℝ) ^ 2 - (B : ℝ) ^ 2)) - 2) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hBpos : 0 < (B : ℝ) := (Real.sqrt_nonneg _).trans_lt hB₁
  have hBN : 1 ≤ B := by
    have h : 0 < B := by exact_mod_cast hBpos
    omega
  have hBp : B < p := by exact_mod_cast (show (B : ℝ) < p by linarith)
  have hp2 : 2 < p := by
    have h : (1 : ℝ) ≤ B := by exact_mod_cast hBN
    exact_mod_cast (show (2 : ℝ) < p by linarith)
  have ha2 : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) (Int.natCast_dvd_natCast.mp h)
    · exact ha h
  have hsin (h : ℕ) (hh : h ∈ Icc 1 B) : Real.sin (2 * Real.pi * (a : ℝ) * h / p) ≠ 0 := by
    intro hs
    obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hs
    have hreal : (z : ℝ) * p = 2 * (a : ℝ) * h := by
      rw [eq_div_iff hpR.ne'] at hz
      apply mul_left_cancel₀ Real.pi_ne_zero
      linear_combination hz
    have hint : z * (p : ℤ) = (2 * a) * (h : ℤ) := by exact_mod_cast hreal
    have hd : (p : ℤ) ∣ (2 * a) * (h : ℤ) := ⟨z, by rw [← hint, mul_comm]⟩
    have hdiv := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left ha2
    have hn : p ∣ h := Int.natCast_dvd_natCast.mp hdiv
    obtain ⟨hh1, hh2⟩ := mem_Icc.mp hh
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hn
  have htri := real_quadratic_bound p B (a : ℝ) (b : ℝ) (c : ℝ)
    (fun h hh ↦ hsin h (by simp only [mem_Ico, mem_Icc] at hh ⊢; omega))
  have he :
      (∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p)) =
      ∑ x ∈ range B,
        exp (I * ((2 * Real.pi * ((a : ℝ) * ((x : ℝ) + 1) ^ 2 +
          (b : ℝ) * ((x : ℝ) + 1) + (c : ℝ)) / p : ℝ) : ℂ)) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply sum_congr rfl
    intro x _
    congr 1
    push_cast
    ring
  rw [← he] at htri
  let r (h : ℕ) : ℝ := 1 / |Real.sin (2 * Real.pi * (a : ℝ) * h / p)|
  let f (h : ℕ) : ℝ := min ((B - h : ℕ) : ℝ) (r h)
  change _ ≤ (B : ℝ) + 2 * ∑ h ∈ Ico 1 B, f h at htri
  have hrB : 1 ≤ r B := by
    dsimp [r]
    rw [le_div_iff₀ (abs_pos.mpr (hsin B (mem_Icc.mpr ⟨hBN, le_rfl⟩)))]
    simpa only [one_mul] using Real.abs_sin_le_one (2 * Real.pi * (a : ℝ) * B / p)
  have extend (g : ℕ → ℝ) (hfg : ∀ h ∈ Ico 1 B, f h ≤ g h) (hg : 1 ≤ g B) :
      (∑ h ∈ Ico 1 B, f h) + 1 ≤ ∑ h ∈ Icc 1 B, g h := by
    have he : (∑ h ∈ Icc 1 B, g h) = (∑ h ∈ Ico 1 B, g h) + g B := by
      rw [← Ico_add_one_right_eq_Icc,
        ← sum_Ico_consecutive g hBN (by omega : B ≤ B + 1), Nat.Ico_succ_singleton, sum_singleton]
    rw [he]
    exact add_le_add (sum_le_sum hfg) hg
  have hmin := extend (fun h ↦ min (B : ℝ) (r h))
    (fun h _ ↦ min_le_min (by exact_mod_cast Nat.sub_le B h) le_rfl)
    (le_min (by exact_mod_cast hBN) hrB)
  have hplain := extend r (fun h _ ↦ min_le_right _ _) hrB
  have hBπ : Real.sqrt (p / Real.pi) < (B : ℝ) := by
    apply lt_of_le_of_lt (Real.sqrt_le_sqrt _) hB₁
    exact div_le_self hpR.le (by linarith [Real.pi_gt_three])
  have hs₁ := sum_min_one_div_abs_sin_lt p hp (2 * a) ha2 B hBπ hB₂
  have hs₂ := sum_one_div_abs_sin_lt p hp (2 * a) ha2 B hBN hB₂
  have hsarg (h : ℕ) : Real.pi * ((2 * a : ℤ) : ℝ) * h / p =
      2 * Real.pi * (a : ℝ) * h / p := by push_cast; ring
  simp_rw [hsarg] at hs₁ hs₂
  change (∑ h ∈ Icc 1 B, min (B : ℝ) (r h)) < _ at hs₁
  change (∑ h ∈ Icc 1 B, r h) < _ at hs₂
  have hlog : Real.log (Real.pi * (B : ℝ) ^ 2 / p) =
      Real.log Real.pi + Real.log ((B : ℝ) ^ 2 / p) := by
    rw [mul_div_assoc, Real.log_mul Real.pi_ne_zero (by positivity)]
  have hc₁ : (2 / Real.pi * (Real.log Real.pi + 1)) * p ≤ 1.366 * p := by
    apply mul_le_mul_of_nonneg_right _ hpR.le
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    linarith [log_pi_upper, Real.pi_gt_d4]
  have hc₂ : (2 / Real.pi * Real.eulerMascheroniConstant) * p ≤ 0.370 * p := by
    apply mul_le_mul_of_nonneg_right _ hpR.le
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    linarith [gamma_upper, Real.pi_gt_d4]
  have hlinear : (p : ℝ) / Real.pi * (Real.pi * B / p) = B := by field_simp
  let R : ℝ := p * B * (B + 1) / (Real.pi * ((p : ℝ) ^ 2 - (B : ℝ) ^ 2))
  apply le_min
  · have h := hmin.trans hs₁.le
    rw [hlog] at h
    have hbound :
        ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p)‖ ^ 2 ≤
        B + 2 * ((p : ℝ) / Real.pi *
          (Real.log Real.pi + Real.log ((B : ℝ) ^ 2 / p) + 1 + Real.pi * B / p) + R) - 2 := by
      linarith
    have he : B + 2 * ((p : ℝ) / Real.pi *
        (Real.log Real.pi + Real.log ((B : ℝ) ^ 2 / p) + 1 + Real.pi * B / p) + R) - 2 =
        2 * p / Real.pi * Real.log ((B : ℝ) ^ 2 / p) +
          (2 / Real.pi * (Real.log Real.pi + 1)) * p + 3 * B + 2 * R - 2 := by
      rw [mul_add ((p : ℝ) / Real.pi), hlinear]
      ring
    rw [he] at hbound
    linear_combination hbound + hc₁
  · have h := hplain.trans hs₂.le
    have hbound :
        ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p)‖ ^ 2 ≤
        B + 2 * ((p : ℝ) / Real.pi *
          (Real.log B + Real.eulerMascheroniConstant + 1 / (2 * B)) + R) - 2 := by linarith
    have he : B + 2 * ((p : ℝ) / Real.pi *
        (Real.log B + Real.eulerMascheroniConstant + 1 / (2 * B)) + R) - 2 =
        2 * p / Real.pi * Real.log B + (2 / Real.pi * Real.eulerMascheroniConstant) * p + B +
          p / (Real.pi * B) + 2 * R - 2 := by ring
    rw [he] at hbound
    linear_combination hbound + hc₂

@[expose] public section

/-- **Incomplete quadratic exponential sums of medium length.** Let $p$ be a prime, write
$e_p(t) = e^{2\pi i t/p}$, let $a, b, c$ be integers with $p \nmid a$, and let $B$ be an integer
with $\sqrt{p} < B < p/2$. Then $\left|\sum_{x=1}^{B} e_p(a x^2 + b x + c)\right| <
\sqrt{\frac{2}{\pi} \, p \log \frac{16.6 B^2}{p}}$.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.2 (`integers-2025-A48-thm-1-2`). -/
public theorem norm_incomplete_quadratic_sum_lt (p : ℕ) (hp : p.Prime) (a b c : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (B : ℕ) (hB₁ : Real.sqrt p < B) (hB₂ : (B : ℝ) < p / 2) :
    ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((a * x ^ 2 + b * x + c : ℤ) : ℂ) / p)‖ <
      Real.sqrt ((2 / Real.pi) * p * Real.log (16.6 * B ^ 2 / p))
    := by
  have hBpos : 0 < (B : ℝ) := (Real.sqrt_nonneg _).trans_lt hB₁
  have hBsq : (p : ℝ) < (B : ℝ) ^ 2 := (Real.sqrt_lt' hBpos).mp hB₁
  have hB3 : 3 ≤ B := by
    by_contra h
    have hB2 : (B : ℝ) ≤ 2 := by exact_mod_cast (show B ≤ 2 by omega)
    nlinarith [mul_nonneg hBpos.le (show 0 ≤ 2 - (B : ℝ) by linarith)]
  have hp7 : (7 : ℝ) ≤ p := by
    have h3 : (3 : ℝ) ≤ B := by exact_mod_cast hB3
    have h : 7 ≤ p := by exact_mod_cast (show (6 : ℝ) < p by linarith)
    exact_mod_cast h
  have hs := sharpened_quadratic_bound p hp a b c ha B hB₁ hB₂
  rw [Real.lt_sqrt (norm_nonneg _)]
  by_cases hSplit : (B : ℝ) ≤ (17 / 125) * p + 3 / 5
  · have hp45 : (45 : ℝ) ≤ p := by
      by_contra h
      have hp44 : (p : ℝ) ≤ 44 := by
        have hn : p < 45 := by exact_mod_cast (lt_of_not_ge h)
        exact_mod_cast (show p ≤ 44 by omega)
      have hC : 0 ≤ (17 / 125 : ℝ) * p + 3 / 5 := by positivity
      have hBC : (B : ℝ) ^ 2 ≤ ((17 / 125 : ℝ) * p + 3 / 5) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 7 by linarith)
        (show 0 ≤ 44 - (p : ℝ) by linarith)]
    exact (hs.trans (min_le_left _ _)).trans_lt
      (first_numerical_bound p B hp45 hBpos hSplit)
  · have hExtra : (45 : ℝ) ≤ p ∨ (17 / 125 : ℝ) * p + 4 / 5 ≤ B := by
      by_cases hp45 : (45 : ℝ) ≤ p
      · exact Or.inl hp45
      · right
        have hp44 : (p : ℝ) ≤ 44 := by
          have hn : p < 45 := by exact_mod_cast (lt_of_not_ge hp45)
          exact_mod_cast (show p ≤ 44 by omega)
        by_cases hB7 : 7 ≤ B
        · have h7 : (7 : ℝ) ≤ B := by exact_mod_cast hB7
          linarith
        · have h3 : (3 : ℝ) ≤ B := by exact_mod_cast hB3
          have h6 : (B : ℝ) ≤ 6 := by exact_mod_cast (show B ≤ 6 by omega)
          nlinarith [mul_nonneg (show 0 ≤ (B : ℝ) - 3 by linarith)
            (show 0 ≤ 6 - (B : ℝ) by linarith)]
    exact (hs.trans (min_le_right _ _)).trans_lt
      (second_numerical_bound p B hp7 hBpos hB₂ (le_of_lt (lt_of_not_ge hSplit)) hExtra)

end

end MetaMathlibExt
