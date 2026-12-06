/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Short incomplete exponential sums of monic cubics

The norm of the incomplete sum of `exp (2πi (x³ + b x² + c x) / p)` satisfies both
logarithmic bounds when `p` is prime and `4 p^(1/3) < B < sqrt (p/12)`.
Two differencing steps and a discrete logarithmic estimate bound its fourth power.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.4.
-/

namespace MetaMathlibExt

open Complex Finset

private lemma min_le_log_step (B C : ℝ) (hB : 0 < B) (hC : 0 < C)
    (k : ℕ) (hk : 1 ≤ k) :
    min B (C / k) ≤ 2 * C *
      (Real.log ((k : ℝ) + C / B) - Real.log ((k : ℝ) - 1 + C / B)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : 0 < C / B := div_pos hC hB
  have hx : 0 < (k : ℝ) + C / B := by positivity
  have hy : 0 < (k : ℝ) - 1 + C / B := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have hfrac : 1 - (((k : ℝ) + C / B) / ((k : ℝ) - 1 + C / B))⁻¹ =
      1 / ((k : ℝ) + C / B) := by
    field_simp
    ring
  rw [hfrac] at hlog
  have hmin : min B (C / k) ≤ 2 * C / ((k : ℝ) + C / B) := by
    by_cases h : (k : ℝ) ≤ C / B
    · apply (min_le_left _ _).trans
      rw [le_div_iff₀ hx]
      have hd : B * (C / B) = C := by field_simp
      nlinarith
    · apply (min_le_right _ _).trans
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < k) hx]
      nlinarith
  apply hmin.trans
  convert mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * C) using 1
  ring

private lemma sum_min_le_log (B : ℕ) (hB : 0 < B) (C : ℝ) (hC : 0 < C) :
    (∑ k ∈ Icc 1 B, min (B : ℝ) (C / k)) ≤
      2 * C * Real.log (1 + (B : ℝ) ^ 2 / C) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have ht := sum_le_sum (s := Icc 1 B) fun k hk =>
    min_le_log_step (B : ℝ) C hBR hC k (mem_Icc.mp hk).1
  have hsum : (∑ k ∈ Icc 1 B,
      (Real.log ((k : ℝ) + C / B) - Real.log ((k : ℝ) - 1 + C / B))) =
      Real.log ((B : ℝ) + C / B) - Real.log (C / B) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    have h := sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + C / B)) B
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_zero, add_comm] using h
  rw [← mul_sum, hsum] at ht
  have hratio : ((B : ℝ) + C / B) / (C / B) = 1 + (B : ℝ) ^ 2 / C := by
    field_simp
    ring
  simpa only [← Real.log_div (by positivity : (B : ℝ) + C / B ≠ 0)
    (by positivity : C / (B : ℝ) ≠ 0), hratio] using ht

open scoped ComplexConjugate in
private lemma norm_sum_sq_le_shift_sums (B : ℕ) (f : ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) :
    ‖∑ x ∈ Icc 1 B, f x‖ ^ 2 ≤ (B : ℝ) +
      2 * ∑ h ∈ Icc 1 (B - 1), ‖∑ x ∈ Icc 1 (B - h), f (x + h) * conj (f x)‖ := by
  let K (x y : ℕ) := (f y * conj (f x)).re
  have hsym (x y : ℕ) : K x y = K y x := by
    simp only [K, mul_re, conj_re, conj_im]
    ring
  have hdiag (x : ℕ) : K x x = 1 := by
    dsimp only [K]
    rw [Complex.mul_conj', ← ofReal_pow, ofReal_re, hf, one_pow]
  have hsum : ‖∑ x ∈ Icc 1 B, f x‖ ^ 2 =
      ∑ x ∈ Ico 1 (B + 1), ∑ y ∈ Ico 1 (B + 1), K x y := by
    rw [← Ico_add_one_right_eq_Icc]
    have h := congrArg Complex.re (Complex.mul_conj' (∑ x ∈ Ico 1 (B + 1), f x))
    simp only [← ofReal_pow, ofReal_re] at h
    rw [← h]
    change Complex.reCLM _ = _
    simp only [map_sum, mul_sum, sum_mul, Complex.reCLM_apply, K]
  have hsplit (x : ℕ) (hx : x ∈ Ico 1 (B + 1)) :
      ∑ y ∈ Ico 1 (B + 1), K x y =
        (∑ y ∈ Ico 1 x, K x y) + 1 + ∑ y ∈ Ico (x + 1) (B + 1), K x y := by
    obtain ⟨hx1, hx2⟩ := mem_Ico.mp hx
    rw [← sum_Ico_consecutive (K x) hx1 hx2.le,
      ← sum_Ico_consecutive (K x) (Nat.le_succ x) (by omega : x + 1 ≤ B + 1),
      Nat.Ico_succ_singleton, sum_singleton, hdiag, add_assoc]
  have hswap : (∑ x ∈ Ico 1 (B + 1), ∑ y ∈ Ico 1 x, K x y) =
      ∑ x ∈ Ico 1 (B + 1), ∑ y ∈ Ico (x + 1) (B + 1), K x y := by
    rw [sum_Ico_Ico_comm']
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hsym _ _
  have hshift : (∑ x ∈ Ico 1 (B + 1), ∑ y ∈ Ico (x + 1) (B + 1), K x y) =
      ∑ h ∈ Icc 1 (B - 1), (∑ x ∈ Icc 1 (B - h), f (x + h) * conj (f x)).re := by
    simp_rw [← Complex.reCLM_apply, map_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun v ↦ ⟨v.2 - v.1, v.1⟩) (fun v ↦ ⟨v.2, v.2 + v.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hy
      simp only [mem_sigma, mem_Ico, mem_Icc] at hy ⊢
      omega
    · rintro ⟨h, x⟩ hx
      simp only [mem_sigma, mem_Ico, mem_Icc] at hx ⊢
      omega
    · rintro ⟨x, y⟩ hy
      simp only [mem_sigma, mem_Ico] at hy
      change (⟨x, x + (y - x)⟩ : Σ _ : ℕ, ℕ) = ⟨x, y⟩
      congr 1
      omega
    · rintro ⟨h, x⟩ _
      simp
    · rintro ⟨x, y⟩ hy
      simp only [mem_sigma, mem_Ico] at hy
      change K x y = K x (x + (y - x))
      congr 1
      omega
  rw [hsum, sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, hswap, sum_const,
    nsmul_eq_mul, mul_one, Nat.card_Ico, Nat.add_sub_cancel, hshift]
  have hle := sum_le_sum fun h (_ : h ∈ Icc 1 (B - 1)) =>
    Complex.re_le_norm (∑ x ∈ Icc 1 (B - h), f (x + h) * conj (f x))
  linarith

private lemma linear_sum_norm_le (θ α : ℝ) (m : ℕ) (hθ : 0 < θ)
    (hθπ : θ ≤ Real.pi) :
    ‖∑ x ∈ Icc 1 m, exp (I * ((α + θ * x : ℝ) : ℂ))‖ ≤
      min (m : ℝ) (Real.pi / θ) := by
  let z := exp (I * (θ : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hfactor : (∑ x ∈ Icc 1 m, exp (I * ((α + θ * x : ℝ) : ℂ))) =
      exp (I * (α : ℂ)) * ∑ x ∈ Icc 1 m, z ^ x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  apply le_min
  · calc
      _ ≤ ∑ x ∈ Icc 1 m, ‖z ^ x‖ := norm_sum_le _ _
      _ = m := by simp [norm_pow, hz, Nat.card_Icc]
  · have hsin : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hchord : ‖z - 1‖ = 2 * Real.sin (θ / 2) := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one θ, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsin]
    have hh := congrArg (fun w : ℂ => ‖w‖) (geom_sum_Ico_mul z (by omega : 1 ≤ m + 1))
    rw [norm_mul, hchord, Ico_add_one_right_eq_Icc] at hh
    have hle := norm_sub_le (z ^ (m + 1)) (z ^ 1)
    simp only [norm_pow, hz, one_pow] at hle
    have hsinlower := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    have hunit : ‖∑ x ∈ Icc 1 m, z ^ x‖ ≤ 1 / Real.sin (θ / 2) := by
      rw [le_div_iff₀ hsin]
      linarith
    apply hunit.trans
    rw [div_le_div_iff₀ hsin hθ]
    have h' : θ / Real.pi ≤ Real.sin (θ / 2) := by
      convert hsinlower using 1
      ring
    rw [div_le_iff₀ Real.pi_pos] at h'
    nlinarith

open scoped ComplexConjugate in
private lemma quadratic_norm_sq_le (P a d e : ℝ) (hP : 0 < P) (ha : 0 < a)
    (B m : ℕ) (hm : m ≤ B) (hBa : 4 * a * B ≤ P) :
    ‖∑ x ∈ Icc 1 m, exp (I * ((2 * Real.pi *
      (a * (x : ℝ) ^ 2 + d * x + e) / P : ℝ) : ℂ))‖ ^ 2 ≤
      (B : ℝ) + 2 * ∑ k ∈ Icc 1 B, min (B : ℝ) (P / (4 * a * k)) := by
  let f (x : ℕ) := exp (I * ((2 * Real.pi *
    (a * (x : ℝ) ^ 2 + d * x + e) / P : ℝ) : ℂ))
  have hbase := norm_sum_sq_le_shift_sums m f
    (fun x => Complex.norm_exp_I_mul_ofReal _)
  have hterm (k : ℕ) (hk : k ∈ Icc 1 (m - 1)) :
      ‖∑ x ∈ Icc 1 (m - k), f (x + k) * conj (f x)‖ ≤
        min (B : ℝ) (P / (4 * a * k)) := by
    have hkpos : (0 : ℝ) < k := by
      exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
    have hkB : (k : ℝ) ≤ B := by exact_mod_cast (show k ≤ B by
      have := (mem_Icc.mp hk).2
      omega)
    let θ := 4 * Real.pi * a * k / P
    let α := 2 * Real.pi * (a * (k : ℝ) ^ 2 + d * k) / P
    have hθ : 0 < θ := by dsimp only [θ]; positivity
    have hθπ : θ ≤ Real.pi := by
      dsimp only [θ]
      rw [div_le_iff₀ hP]
      have h := mul_le_mul_of_nonneg_left hkB (by positivity : 0 ≤ 4 * a)
      have h' := mul_le_mul_of_nonneg_left (h.trans hBa) Real.pi_pos.le
      nlinarith
    have hphase (x : ℕ) : f (x + k) * conj (f x) =
        exp (I * ((α + θ * x : ℝ) : ℂ)) := by
      simp only [f, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add]
      congr 1
      dsimp only [α, θ]
      push_cast
      ring
    simp_rw [hphase]
    have hlin := linear_sum_norm_le θ α (m - k) hθ hθπ
    have hratio : Real.pi / θ = P / (4 * a * k) := by
      dsimp only [θ]
      field_simp
    rw [hratio] at hlin
    exact hlin.trans (min_le_min (by exact_mod_cast (show m - k ≤ B by omega)) le_rfl)
  have hsub : Icc 1 (m - 1) ⊆ Icc 1 B :=
    Icc_subset_Icc le_rfl (by omega)
  have hsum := (sum_le_sum (s := Icc 1 (m - 1)) hterm).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  have hmR : (m : ℝ) ≤ B := by exact_mod_cast hm
  exact hbase.trans (by dsimp only [f] at hbase; linarith)

open scoped ComplexConjugate in
private lemma cubic_fourth_power_le (P b c : ℝ) (hP : 0 < P) (B : ℕ) (hB : 0 < B)
    (hBP : 12 * (B : ℝ) ^ 2 ≤ P) :
    ‖∑ x ∈ Icc 1 B, exp (I * ((2 * Real.pi *
      ((x : ℝ) ^ 3 + b * x ^ 2 + c * x) / P : ℝ) : ℂ))‖ ^ 4 ≤
      5 * (B : ℝ) ^ 3 + (4 / 3) * B * P * Real.log (1 + 12 * (B : ℝ) ^ 3 / P) *
        (1 + Real.log B) := by
  let f (x : ℕ) := exp (I * ((2 * Real.pi *
    ((x : ℝ) ^ 3 + b * x ^ 2 + c * x) / P : ℝ) : ℂ))
  let C (h : ℕ) := ∑ x ∈ Icc 1 (B - h), f (x + h) * conj (f x)
  have hbase := norm_sum_sq_le_shift_sums B f (fun x => Complex.norm_exp_I_mul_ofReal _)
  change ‖∑ x ∈ Icc 1 B, f x‖ ^ 2 ≤ (B : ℝ) + 2 * ∑ h ∈ Icc 1 (B - 1), ‖C h‖ at hbase
  let s := insert 0 (Icc 1 (B - 1))
  let g (h : ℕ) := if h = 0 then (B : ℝ) else 2 * ‖C h‖
  have hnot : 0 ∉ Icc 1 (B - 1) := by simp
  have hg (h : ℕ) (hh : h ∈ Icc 1 (B - 1)) : g h = 2 * ‖C h‖ := by
    have hn : h ≠ 0 := by have := (mem_Icc.mp hh).1; omega
    simp only [g, ite_eq_right hn]
  have hgsum : (∑ h ∈ s, g h) = (B : ℝ) + 2 * ∑ h ∈ Icc 1 (B - 1), ‖C h‖ := by
    rw [sum_insert hnot, sum_congr rfl hg, ← mul_sum]
    simp only [g, ite_eq_left rfl]
  have hgsq : (∑ h ∈ s, g h ^ 2) = (B : ℝ) ^ 2 +
      4 * ∑ h ∈ Icc 1 (B - 1), ‖C h‖ ^ 2 := by
    rw [sum_insert hnot]
    simp only [g, ite_eq_left rfl]
    have heq := sum_congr rfl (fun h hh => congrArg (fun t : ℝ => t ^ 2) (hg h hh))
    rw [heq]
    simp_rw [mul_pow]
    rw [← mul_sum]
    norm_num
  have hcard : s.card = B := by
    simp only [s, card_insert_of_notMem hnot, Nat.card_Icc]
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq s g (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hgsum, hgsq, hcard] at hcs
  rw [mul_comm ((B : ℝ) ^ 2 + 4 * ∑ h ∈ Icc 1 (B - 1), ‖C h‖ ^ 2) (B : ℝ)] at hcs
  have hfourth : ‖∑ x ∈ Icc 1 B, f x‖ ^ 4 ≤
      (B : ℝ) * ((B : ℝ) ^ 2 + 4 * ∑ h ∈ Icc 1 (B - 1), ‖C h‖ ^ 2) := by
    apply le_trans _ hcs
    calc
      _ = (‖∑ x ∈ Icc 1 B, f x‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  let T := ∑ h ∈ Icc 1 B, ∑ k ∈ Icc 1 B, min (B : ℝ) (P / (12 * h * k))
  have hquad (h : ℕ) (hh : h ∈ Icc 1 B) : ‖C h‖ ^ 2 ≤
      (B : ℝ) + 2 * ∑ k ∈ Icc 1 B, min (B : ℝ) (P / (12 * h * k)) := by
    have hhpos : (0 : ℝ) < h := by
      exact_mod_cast (show 0 < h by have := (mem_Icc.mp hh).1; omega)
    have hhB : (h : ℝ) ≤ B := by exact_mod_cast (mem_Icc.mp hh).2
    have hBa : 4 * (3 * (h : ℝ)) * B ≤ P := by
      have ht := mul_le_mul_of_nonneg_right hhB (by positivity : 0 ≤ 12 * (B : ℝ))
      nlinarith
    have hphase : C h = ∑ x ∈ Icc 1 (B - h), exp (I * ((2 * Real.pi *
        (3 * (h : ℝ) * (x : ℝ) ^ 2 + (3 * (h : ℝ) ^ 2 + 2 * b * h) * x +
          ((h : ℝ) ^ 3 + b * h ^ 2 + c * h)) / P : ℝ) : ℂ)) := by
      apply sum_congr rfl
      intro x _
      simp only [f, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add]
      congr 1
      push_cast
      ring
    rw [hphase]
    have hq := quadratic_norm_sq_le P (3 * h) (3 * (h : ℝ) ^ 2 + 2 * b * h)
      ((h : ℝ) ^ 3 + b * h ^ 2 + c * h) hP (by positivity) B (B - h)
      (Nat.sub_le _ _) hBa
    simpa only [show (4 : ℝ) * (3 * h) = 12 * h by ring] using hq
  have hsumquad : (∑ h ∈ Icc 1 (B - 1), ‖C h‖ ^ 2) ≤ (B : ℝ) ^ 2 + 2 * T := by
    calc
      _ ≤ ∑ h ∈ Icc 1 B, ‖C h‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le _ _))
          (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ h ∈ Icc 1 B, ((B : ℝ) + 2 * ∑ k ∈ Icc 1 B,
          min (B : ℝ) (P / (12 * h * k))) := sum_le_sum hquad
      _ = _ := by simp [T, sum_add_distrib, ← mul_sum, Nat.card_Icc]; ring
  let L := Real.log (1 + 12 * (B : ℝ) ^ 3 / P)
  have hL : 0 ≤ L := Real.log_nonneg (by
    have hn : 0 ≤ 12 * (B : ℝ) ^ 3 / P := by positivity
    linarith)
  have ht (h : ℕ) (hh : h ∈ Icc 1 B) :
      (∑ k ∈ Icc 1 B, min (B : ℝ) (P / (12 * h * k))) ≤ P / (6 * h) * L := by
    have hhpos : (0 : ℝ) < h := by
      exact_mod_cast (show 0 < h by have := (mem_Icc.mp hh).1; omega)
    have hhB : (h : ℝ) ≤ B := by exact_mod_cast (mem_Icc.mp hh).2
    have hmin := sum_min_le_log B hB (P / (12 * h)) (by positivity)
    have hrat : (B : ℝ) ^ 2 / (P / (12 * h)) = 12 * h * (B : ℝ) ^ 2 / P := by
      field_simp
    rw [hrat] at hmin
    have hlog : Real.log (1 + 12 * h * (B : ℝ) ^ 2 / P) ≤ L := by
      apply Real.log_le_log (by positivity)
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ hP.le
      have hb := mul_le_mul_of_nonneg_right hhB (sq_nonneg (B : ℝ))
      nlinarith only [hb]
    calc
      _ = ∑ k ∈ Icc 1 B, min (B : ℝ) ((P / (12 * h)) / k) := by
        apply sum_congr rfl
        intro k _
        rw [div_div]
      _ ≤ 2 * (P / (12 * h)) * Real.log (1 + 12 * h * (B : ℝ) ^ 2 / P) := hmin
      _ ≤ 2 * (P / (12 * h)) * L := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = P / (6 * h) * L := by ring
  have hT : T ≤ P / 6 * L * (1 + Real.log B) := by
    have hs := sum_le_sum ht
    have hH : (∑ h ∈ Icc 1 B, 1 / (h : ℝ)) ≤ 1 + Real.log B := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div] using harmonic_le_one_add_log B
    calc
      _ ≤ ∑ h ∈ Icc 1 B, P / (6 * h) * L := hs
      _ = P / 6 * L * ∑ h ∈ Icc 1 B, 1 / (h : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro h _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)
  dsimp only [f] at hfourth
  change _ ≤ 5 * (B : ℝ) ^ 3 + (4 / 3) * B * P * L * (1 + Real.log B)
  have h1 := mul_le_mul_of_nonneg_left hsumquad (by positivity : 0 ≤ 4 * (B : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 8 * (B : ℝ))
  nlinarith

private lemma log_thirteen_lt_three : Real.log 13 < 3 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
  have hs : (13 : ℝ) < ∑ i ∈ range 5, (3 : ℝ) ^ i / i.factorial := by
    norm_num [sum_range_succ, Nat.factorial]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (hs.trans_le h)

private lemma coarse_lt_log_product (P Y : ℝ) (hY : 4 < Y)
    (hPY : 12 * Y ^ 2 < P) (hX : 64 < Y ^ 3 / P) :
    5 * Y ^ 3 + (4 / 3) * Y * P * Real.log (1 + 12 * Y ^ 3 / P) *
      (1 + Real.log Y) < Y * P * Real.log (Y ^ 3 / P) * Real.log (Y * P) := by
  have hY0 : 0 < Y := by linarith
  have hP : 0 < P := lt_trans (by positivity) hPY
  have hX0 : 0 < Y ^ 3 / P := by positivity
  have hlog4 : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_two_gt_d9]
  have hlog8 : 2 < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_two_gt_d9]
  have hlog64 : 4 < Real.log 64 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.log_two_gt_d9]
  have ha : 1 < Real.log Y := hlog4.trans (Real.log_lt_log (by norm_num) hY)
  have ht : 4 < Real.log (Y ^ 3 / P) := hlog64.trans (Real.log_lt_log (by norm_num) hX)
  have h12 : 2 < Real.log 12 := hlog8.trans (Real.log_lt_log (by norm_num) (by norm_num))
  have hpLog := Real.log_lt_log (by positivity : 0 < 12 * Y ^ 2) hPY
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hpLog
  norm_num only [Nat.cast_ofNat] at hpLog
  have huEq : Real.log (Y * P) = Real.log Y + Real.log P := Real.log_mul hY0.ne' hP.ne'
  have hu : 5 < Real.log (Y * P) := by rw [huEq]; linarith
  have hH : 1 + Real.log Y ≤ (2 / 5) * Real.log (Y * P) := by rw [huEq]; linarith
  have hL : Real.log (1 + 12 * Y ^ 3 / P) < (7 / 4) * Real.log (Y ^ 3 / P) := by
    calc
      _ ≤ Real.log (13 * (Y ^ 3 / P)) := Real.log_le_log (by positivity) (by
        rw [mul_div_assoc]
        linarith only [hX])
      _ = Real.log 13 + Real.log (Y ^ 3 / P) := Real.log_mul (by norm_num) hX0.ne'
      _ < 3 + Real.log (Y ^ 3 / P) := by linarith only [log_thirteen_lt_three]
      _ < _ := by linarith
  have hprod : Real.log (1 + 12 * Y ^ 3 / P) * (1 + Real.log Y) <
      (7 / 10) * Real.log (Y ^ 3 / P) * Real.log (Y * P) := by
    calc
      _ < ((7 / 4) * Real.log (Y ^ 3 / P)) * (1 + Real.log Y) :=
        mul_lt_mul_of_pos_right hL (by linarith)
      _ ≤ ((7 / 4) * Real.log (Y ^ 3 / P)) * ((2 / 5) * Real.log (Y * P)) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by ring
  have htu : 20 < Real.log (Y ^ 3 / P) * Real.log (Y * P) := by
    nlinarith [mul_pos (by linarith : 0 < Real.log (Y ^ 3 / P) - 4)
      (by linarith : 0 < Real.log (Y * P) - 5)]
  have hscaled := mul_lt_mul_of_pos_left hprod (by positivity : 0 < (4 / 3) * Y * P)
  have hcubic := mul_lt_mul_of_pos_left hPY (by positivity : 0 < (5 / 12) * Y)
  have hgap := mul_lt_mul_of_pos_left htu (by positivity : 0 < Y * P / 15)
  nlinarith only [hscaled, hcubic, hgap, mul_pos hY0 hP]

@[expose] public section

/-- **Bounds for short incomplete exponential sums of monic cubics.** Let $p$ be a prime, write
$e_p(t) = e^{2\pi i t/p}$, let $b, c$ be integers, let $B$ be an integer with
$4 p^{1/3} < B < \sqrt{p/12}$, and put $S = \sum_{x=1}^{B} e_p(x^3 + b x^2 + c x)$. Then
$|S| < (Bp)^{1/4} \left(\log \frac{B^3}{p}\right)^{1/4} (\log (Bp))^{1/4}$ and
$|S| < (Bp)^{1/4} (\log p)^{1/2}$.

The second bound is stated on the same range $4 p^{1/3} < B < \sqrt{p/12}$ as the first,
although the source states it for $B < \sqrt{p/12}$.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.4 (`integers-2025-A48-thm-1-4`). -/
public theorem norm_incomplete_monic_cubic_sum_lt (p : ℕ) (hp : p.Prime) (b c : ℤ)
    (B : ℕ) (hB₁ : 4 * (p : ℝ) ^ ((1 : ℝ) / 3) < B) (hB₂ : (B : ℝ) < Real.sqrt (p / 12)) :
    ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((x ^ 3 + b * x ^ 2 + c * x : ℤ) : ℂ) / p)‖ <
        ((B : ℝ) * p) ^ ((1 : ℝ) / 4) * Real.log ((B : ℝ) ^ 3 / p) ^ ((1 : ℝ) / 4) *
          Real.log ((B : ℝ) * p) ^ ((1 : ℝ) / 4) ∧
      ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((x ^ 3 + b * x ^ 2 + c * x : ℤ) : ℂ) / p)‖ <
        ((B : ℝ) * p) ^ ((1 : ℝ) / 4) * Real.log p ^ ((1 : ℝ) / 2)
 := by
  have hP : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hroot : ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = p := by
    simpa using Real.rpow_inv_natCast_pow (x := (p : ℝ)) (n := 3) hP.le (by decide)
  have hroot1 : 1 ≤ (p : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast hp.one_le) (by norm_num)
  have hB4 : (4 : ℝ) < B := lt_of_le_of_lt (by linarith) hB₁
  have hBpos : 0 < B := by exact_mod_cast (show (0 : ℝ) < B by linarith)
  have hB12 : 12 * (B : ℝ) ^ 2 < p := by
    have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p / 12)
    nlinarith [Real.sqrt_nonneg ((p : ℝ) / 12)]
  have hcubed : (4 * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (B : ℝ) ^ 3 := by gcongr
  rw [mul_pow, hroot] at hcubed
  have hX : 64 < (B : ℝ) ^ 3 / p := by
    rw [lt_div_iff₀ hP]
    norm_num only [Nat.cast_ofNat] at hcubed
    nlinarith only [hcubed]
  have hcore := cubic_fourth_power_le (p : ℝ) (b : ℝ) (c : ℝ) hP B hBpos hB12.le
  have hphase (x : ℕ) : exp (I * ((2 * Real.pi *
      ((x : ℝ) ^ 3 + b * x ^ 2 + c * x) / p : ℝ) : ℂ)) =
      exp (2 * Real.pi * I * ((x ^ 3 + b * x ^ 2 + c * x : ℤ) : ℂ) / p) := by
    congr 1
    push_cast
    ring
  simp_rw [hphase] at hcore
  let S := ∑ x ∈ Icc 1 B,
    exp (2 * Real.pi * I * ((x ^ 3 + b * x ^ 2 + c * x : ℤ) : ℂ) / p)
  have hfourth : ‖S‖ ^ 4 < (B : ℝ) * p * Real.log ((B : ℝ) ^ 3 / p) *
      Real.log ((B : ℝ) * p) :=
    hcore.trans_lt (coarse_lt_log_product (p : ℝ) (B : ℝ) hB4 hB12 hX)
  have ht : 0 < Real.log ((B : ℝ) ^ 3 / p) := Real.log_pos (by linarith)
  have hpLog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hBP : 0 < (B : ℝ) * p := by positivity
  have hu : 0 < Real.log ((B : ℝ) * p) := Real.log_pos (by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    nlinarith)
  have hfirstPow : (((B : ℝ) * p) ^ ((1 : ℝ) / 4) *
      Real.log ((B : ℝ) ^ 3 / p) ^ ((1 : ℝ) / 4) *
      Real.log ((B : ℝ) * p) ^ ((1 : ℝ) / 4)) ^ 4 =
      (B : ℝ) * p * Real.log ((B : ℝ) ^ 3 / p) * Real.log ((B : ℝ) * p) := by
    rw [mul_pow, mul_pow]
    rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hBP.le (by decide),
      Real.rpow_inv_natCast_pow ht.le (by decide),
      Real.rpow_inv_natCast_pow hu.le (by decide)]
  have hpY := Real.log_lt_log (by positivity : (0 : ℝ) < 12 * (B : ℝ) ^ 2) hB12
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hpY
  norm_num only [Nat.cast_ofNat] at hpY
  have h12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hYhalf : Real.log B < Real.log p / 2 := by linarith
  have htHalf : Real.log ((B : ℝ) ^ 3 / p) < Real.log p / 2 := by
    rw [Real.log_div (by positivity) hP.ne', Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have huHalf : Real.log ((B : ℝ) * p) < (3 / 2) * Real.log p := by
    rw [Real.log_mul (by positivity) hP.ne']
    linarith
  have hlogprod : Real.log ((B : ℝ) ^ 3 / p) * Real.log ((B : ℝ) * p) < Real.log p ^ 2 := by
    calc
      _ < (Real.log p / 2) * Real.log ((B : ℝ) * p) := mul_lt_mul_of_pos_right htHalf hu
      _ ≤ (Real.log p / 2) * ((3 / 2) * Real.log p) :=
        mul_le_mul_of_nonneg_left huHalf.le (by positivity)
      _ < _ := by nlinarith [sq_pos_of_pos hpLog]
  have hsecond : ‖S‖ ^ 4 < (B : ℝ) * p * Real.log p ^ 2 :=
    hfourth.trans (by
      have h := mul_lt_mul_of_pos_left hlogprod hBP
      nlinarith only [h])
  have hsecondPow : (((B : ℝ) * p) ^ ((1 : ℝ) / 4) * Real.log p ^ ((1 : ℝ) / 2)) ^ 4 =
      (B : ℝ) * p * Real.log p ^ 2 := by
    rw [mul_pow, show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hBP.le (by decide)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpLog.le]
    norm_num
  change ‖S‖ < _ ∧ ‖S‖ < _
  constructor
  · by_contra h
    have hpow := pow_le_pow_left₀ (by positivity) (le_of_not_gt h) 4
    rw [hfirstPow] at hpow
    linarith only [hfourth, hpow]
  · by_contra h
    have hpow := pow_le_pow_left₀ (by positivity) (le_of_not_gt h) 4
    rw [hsecondPow] at hpow
    linarith only [hsecond, hpow]

end

end MetaMathlibExt
