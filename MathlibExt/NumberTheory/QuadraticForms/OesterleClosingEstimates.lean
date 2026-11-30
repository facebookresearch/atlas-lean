/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Uniform estimates for the closing constants of Oesterlé's proof

In the last step of Oesterlé's proof of the Goldfeld–Oesterlé class number bound (§3.5), the
error terms in the constants `α₅` and `α₆` tend to `0` as `λ → ∞`, uniformly in `d`, `h` and the
set `P` of primes involved, subject to `d ≥ e^{λh}`. Here `U = (√d/2)^{1/m}` is Oesterlé's
parameter, with `1 ≤ m ≤ √(h/2) + 1`; `V = (d/4)^{1/h}`; and `P` is a set of primes with at most
`log₂ h + 1` elements. For a fundamental discriminant `-d` with class number `h`, `m` is
Oesterlé's parameter of Lemme 1 and `P` the set of primes dividing `d` other than the largest one.
The proof bounds every term by `exp(-y) y^k ≤ k!`, using `log U ≥ log d/(8√h) ≥ λ√h/8`.

## Main results

* `MetaMathlibExt.exists_closingErrorTerms_le`: for `ε > 0` there is `λ₁` such that, whenever
  `d ≥ e^{λ₁h}`, each of the seven error terms has absolute value at most `ε`.
-/

@[expose] public section

set_option autoImplicit false

open Real

namespace MetaMathlibExt

-- `exp (-y) y ^ k ≤ k!` for `y ≥ 0`.
private theorem exp_neg_mul_pow_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    exp (-y) * y ^ k ≤ k.factorial := by
  have h1 := pow_div_factorial_le_exp y hy k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have h2 : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (-y)]

-- `log₂ h + 1 ≤ 3h` for `h ≥ 1`, from `h < 2 ^ h`.
private theorem logb_two_add_one_le {h : ℕ} (hh : 1 ≤ h) : logb 2 h + 1 ≤ 3 * (h : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h1 : (h : ℝ) < 2 ^ h := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : logb 2 h < h := by
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by linarith) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  linarith

-- For `1 ≤ h`, `0 < λ` and `0 ≤ C`: a sum over a finite set of primes of terms in `[0, C]`,
-- divided by `log d ≥ λ h`, is at most `3C/λ` when the set has at most `log₂ h + 1` elements.
private theorem sum_div_log_le {P : Finset ℕ} {f : ℕ → ℝ} {C lam d : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hlam : 0 < lam) (hC : 0 ≤ C) (hcard : (P.card : ℝ) ≤ logb 2 h + 1) (hd : lam * h ≤ log d)
    (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ C) :
    0 ≤ (log d)⁻¹ * ∑ p ∈ P, f p ∧ (log d)⁻¹ * ∑ p ∈ P, f p ≤ 3 * C / lam := by
  have hL : 0 < log d := lt_of_lt_of_le (by positivity) hd
  have hs0 : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg fun p hp => (hf p hp).1
  have hs : ∑ p ∈ P, f p ≤ P.card * C := by
    have := Finset.sum_le_sum fun p hp => (hf p hp).2
    simpa [mul_comm] using this
  have hcard' : (P.card : ℝ) ≤ 3 * h := hcard.trans (logb_two_add_one_le hh)
  refine ⟨mul_nonneg (inv_nonneg.mpr hL.le) hs0, ?_⟩
  rw [inv_mul_le_iff₀ hL, ← mul_div_assoc, le_div_iff₀ hlam]
  nlinarith [mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right hcard' hC)) hlam.le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 3 * C by positivity)]

-- `x ≤ log d` from `exp x ≤ d`.
private theorem le_log_of_exp_le {x d : ℝ} (hd : exp x ≤ d) : x ≤ log d :=
  (log_exp x).symm.le.trans (log_le_log (exp_pos _) hd)

-- `0 ≤ -2 log (1 - 2^{-1/4})`.
private theorem closing_C_nonneg : 0 ≤ -2 * log (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ)) := by
  have hc1 : (2 : ℝ) ^ (-(1 / 4) : ℝ) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hc0 : 0 < (2 : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  linarith [log_nonpos (x := 1 - (2 : ℝ) ^ (-(1 / 4) : ℝ)) (by linarith) (by linarith)]

-- `√(exp x) = exp (x / 2)`.
private theorem sqrt_exp_eq (x : ℝ) : √(exp x) = exp (x / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le, ← exp_add]
  congr 1
  ring

-- The bound behind `h/U` and `U^{-1/2} log₂ h`: if `t ≥ 1`, `λ ≥ 1`, `z ≥ 0`, `λ t ≤ 16 z` and
-- `z ≤ w`, then `t² e^{-w} λ ≤ 24576`.
private theorem sq_mul_exp_neg_mul_le {t lam z w : ℝ} (ht : 1 ≤ t) (hlam : 1 ≤ lam) (hz : 0 ≤ z)
    (hzl : lam * t ≤ 16 * z) (hzw : z ≤ w) : t ^ 2 * exp (-w) * lam ≤ 24576 := by
  have e1 := exp_neg_mul_pow_le 3 hz
  norm_num [Nat.factorial] at e1
  have e2 : exp (-w) ≤ exp (-z) := exp_le_exp.mpr (by linarith)
  calc t ^ 2 * exp (-w) * lam ≤ exp (-z) * (t ^ 2 * lam) := by
        rw [mul_comm (t ^ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_right e2 (by positivity)
    _ ≤ exp (-z) * (16 * z) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hzl 3)
        rw [show (lam * t) ^ 3 = (t ^ 2 * lam) * (lam ^ 2 * t) by ring]
        exact le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlam) ht)
    _ = 4096 * (exp (-z) * z ^ 3) := by ring
    _ ≤ 24576 := by linarith

-- The bound behind `(h/√U)(|log(dM/U)| + 3)⁴`: if `t ≥ 1`, `λ ≥ 1`, `z ≥ 0`, `λ t ≤ 16 z` and
-- `z ≤ w`, then `t² e^{-w} (48 t z)⁴ λ ≤ 48⁴ 16⁶ 10!`.
private theorem sq_mul_exp_neg_mul_pow_le {t lam z w : ℝ} (ht : 1 ≤ t) (hlam : 1 ≤ lam)
    (hz : 0 ≤ z) (hzl : lam * t ≤ 16 * z) (hzw : z ≤ w) :
    t ^ 2 * exp (-w) * (48 * t * z) ^ 4 * lam ≤ 48 ^ 4 * 16 ^ 6 * 3628800 := by
  have e1 := exp_neg_mul_pow_le 10 hz
  norm_num [Nat.factorial] at e1
  have e2 : exp (-w) ≤ exp (-z) := exp_le_exp.mpr (by linarith)
  have ht0 : 0 < t := by linarith
  have ht6 : t ^ 6 * lam ≤ (16 * z) ^ 6 := by
    have h1 : t ^ 6 * lam ≤ (lam * t) ^ 6 := by
      rw [show (lam * t) ^ 6 = (t ^ 6 * lam) * lam ^ 5 by ring]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlam)
    exact h1.trans (pow_le_pow_left₀ (by positivity) hzl 6)
  calc t ^ 2 * exp (-w) * (48 * t * z) ^ 4 * lam
      ≤ t ^ 2 * exp (-z) * (48 * t * z) ^ 4 * lam := by gcongr
    _ = 48 ^ 4 * z ^ 4 * exp (-z) * (t ^ 6 * lam) := by ring
    _ ≤ 48 ^ 4 * z ^ 4 * exp (-z) * (16 * z) ^ 6 := by gcongr
    _ = 48 ^ 4 * 16 ^ 6 * (exp (-z) * z ^ 10) := by ring
    _ ≤ 48 ^ 4 * 16 ^ 6 * 3628800 := by gcongr

-- The bound behind `h/√d`: if `λ t² ≤ L`, then `t² e^{-L/2} λ ≤ 2`.
private theorem sq_mul_exp_neg_half_le {t lam L : ℝ} (hL : lam * t ^ 2 ≤ L) (hL0 : 0 ≤ L) :
    t ^ 2 * exp (-(L / 2)) * lam ≤ 2 := by
  have e1 := exp_neg_mul_pow_le 1 (y := L / 2) (by positivity)
  norm_num [Nat.factorial] at e1
  calc t ^ 2 * exp (-(L / 2)) * lam = exp (-(L / 2)) * (lam * t ^ 2) := by ring
    _ ≤ exp (-(L / 2)) * L := mul_le_mul_of_nonneg_left hL (exp_pos _).le
    _ = 2 * (exp (-(L / 2)) * (L / 2)) := by ring
    _ ≤ 2 := by linarith

-- The bound behind `V^{-1/4} log V`: if `0 ≤ λ` and `λ ≤ 2x`, then `e^{-x/4} x λ ≤ 64`.
private theorem exp_neg_quarter_mul_le {x lam : ℝ} (hx : lam ≤ 2 * x) (hlam : 0 ≤ lam) :
    exp (-(x / 4)) * x * lam ≤ 64 := by
  have hx0 : 0 ≤ x := by linarith
  have e1 := exp_neg_mul_pow_le 2 (y := x / 4) (by positivity)
  norm_num [Nat.factorial] at e1
  calc exp (-(x / 4)) * x * lam ≤ exp (-(x / 4)) * x * (2 * x) := by gcongr
    _ = 32 * (exp (-(x / 4)) * (x / 4) ^ 2) := by ring
    _ ≤ 64 := by linarith

-- The terms of the product: for a prime `p`, `0 ≤ log (1 - p^{-1/4})^{-2} ≤ -2 log (1 - 2^{-1/4})`.
private theorem log_inv_one_sub_rpow_sq_mem {p : ℕ} (hp : p.Prime) :
    0 ≤ log (((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) ∧
      log (((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) ≤ -2 * log (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ)) := by
  have hc1 : (2 : ℝ) ^ (-(1 / 4) : ℝ) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hxp : (p : ℝ) ^ (-(1 / 4) : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4) : ℝ) :=
    rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
  have hxp0 : 0 < (p : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  rw [log_inv, log_pow]
  push_cast
  have h1 : log (1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ≤ 0 := log_nonpos (by linarith) (by linarith)
  have h2 : log (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ)) ≤ log (1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) :=
    log_le_log (by linarith) (by linarith)
  constructor <;> linarith

-- The terms of the sum: for a prime `p`, `0 ≤ p^{-1/2} log p / (1 - p⁻¹) ≤ 4`.
private theorem rpow_mul_log_div_mem {p : ℕ} (hp : p.Prime) :
    0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ∧
      (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hp0 (by norm_num)]; linarith
  have hden : 1 / 2 ≤ 1 - (p : ℝ)⁻¹ := by linarith
  have hlogp : 0 ≤ log p := log_nonneg (by linarith)
  have hsqrt : (p : ℝ) ^ (-(1 / 2) : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← rpow_add hp0]
    norm_num
  have hlog : log p ≤ (p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := log_le_rpow_div hp0.le (by norm_num)
  have hpos : 0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have hnum : (p : ℝ) ^ (-(1 / 2) : ℝ) * log p ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hlog hpos
    rw [mul_div_assoc', hsqrt] at this
    linarith
  have hnum0 : 0 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) * log p := mul_nonneg hpos hlogp
  refine ⟨div_nonneg hnum0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

-- The common setup: with `t = √h`, `U = exp a` and `z = log d / (16 t)`, the inequalities that
-- drive all the estimates.
private theorem closing_setup {d m lam : ℝ} {h : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hmh : m ≤ √((h : ℝ) / 2) + 1) (hlam : 262144 ≤ lam) (hd : exp (lam * h) ≤ d) :
    ∃ t a z : ℝ, 1 ≤ t ∧ t ^ 2 = h ∧ 0 < d ∧ lam * h ≤ log d ∧ (√d / 2) ^ (1 / m) = exp a ∧
      0 ≤ a ∧ a ≤ log d / 2 ∧ 0 ≤ z ∧ z ≤ a / 2 ∧ lam * t ≤ 16 * z ∧ log d = 16 * t * z := by
  have hlam0 : 0 < lam := by linarith
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have ht1 : 1 ≤ √(h : ℝ) := Real.one_le_sqrt.mpr hh1
  have htt : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (by linarith)
  have hm2 : m ≤ 2 * √(h : ℝ) := by linarith [Real.sqrt_le_sqrt (show (h : ℝ) / 2 ≤ h by linarith)]
  have hm0 : 0 < m := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (exp_pos _) hd
  have hLlam : lam * h ≤ log d := le_log_of_exp_le hd
  have hL1 : lam ≤ log d := le_trans (le_mul_of_one_le_right hlam0.le hh1) hLlam
  have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog2' : 0 < log 2 := log_pos (by norm_num)
  have hU : (√d / 2) ^ (1 / m) = exp ((log d / 2 - log 2) / m) := by
    rw [rpow_def_of_pos (by positivity), log_div (by positivity) (by norm_num), log_sqrt hd0.le]
    ring_nf
  have ha_lo : log d / (8 * √(h : ℝ)) ≤ (log d / 2 - log 2) / m := by
    rw [div_le_div_iff₀ (by positivity) hm0]
    nlinarith [mul_le_mul_of_nonneg_left hm2 (show 0 ≤ log d by linarith)]
  have ha_hi : (log d / 2 - log 2) / m ≤ log d / 2 := by
    rw [div_le_iff₀ hm0]
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ log d / 2 by linarith)]
  have hL0 : 0 ≤ log d := by linarith
  refine ⟨√(h : ℝ), (log d / 2 - log 2) / m, log d / (16 * √(h : ℝ)), ht1, htt, hd0, hLlam, hU,
    le_trans (div_nonneg hL0 (by positivity)) ha_lo, ha_hi, div_nonneg hL0 (by positivity), ?_,
    ?_, ?_⟩
  · have : log d / (16 * √(h : ℝ)) = log d / (8 * √(h : ℝ)) / 2 := by field_simp; ring
    linarith
  · rw [show 16 * (log d / (16 * √(h : ℝ))) = log d / √(h : ℝ) by field_simp,
      le_div_iff₀ (by positivity)]
    nlinarith
  · field_simp

-- `h / U` and `h / √d`.
private theorem closing_items_ac {d m lam : ℝ} {h : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hmh : m ≤ √((h : ℝ) / 2) + 1) (hlam : 262144 ≤ lam) (hd : exp (lam * h) ≤ d) :
    (0 ≤ (h : ℝ) / (√d / 2) ^ (1 / m) ∧ (h : ℝ) / (√d / 2) ^ (1 / m) * lam ≤ 24576) ∧
      (0 ≤ (h : ℝ) / √d ∧ (h : ℝ) / √d * lam ≤ 2) := by
  obtain ⟨t, a, z, ht1, htt, hd0, hLlam, hU, -, -, hz0, hz_a, hz_lam, -⟩ :=
    closing_setup hh hm hmh hlam hd
  have hL0 : 0 ≤ log d := le_trans (by positivity) hLlam
  rw [hU, ← exp_log hd0, sqrt_exp_eq, ← htt, div_eq_mul_inv, div_eq_mul_inv, ← exp_neg, ← exp_neg]
  exact ⟨⟨by positivity, sq_mul_exp_neg_mul_le ht1 (by linarith) hz0 hz_lam (by linarith)⟩,
    by positivity, sq_mul_exp_neg_half_le (by rw [htt]; exact hLlam) hL0⟩

-- `(h / √U) (|log (dM/U)| + 3) ^ 4`.
private theorem closing_item_b (M : ℝ) {d m lam : ℝ} {h : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hmh : m ≤ √((h : ℝ) / 2) + 1) (hlam : 262144 ≤ lam) (hA : |log M| + 3 ≤ lam)
    (hd : exp (lam * h) ≤ d) :
    0 ≤ h / √((√d / 2) ^ (1 / m)) * (|log (d * M / (√d / 2) ^ (1 / m))| + 3) ^ 4 ∧
      h / √((√d / 2) ^ (1 / m)) * (|log (d * M / (√d / 2) ^ (1 / m))| + 3) ^ 4 * lam ≤
        48 ^ 4 * 16 ^ 6 * 3628800 := by
  obtain ⟨t, a, z, ht1, htt, hd0, hLlam, hU, ha0, ha_hi, hz0, hz_a, hz_lam, hLz⟩ :=
    closing_setup hh hm hmh hlam hd
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL1 : lam ≤ log d := le_trans (le_mul_of_one_le_right (by linarith) hh1) hLlam
  rw [hU, sqrt_exp_eq]
  have hlogdM : |log (d * M / exp a)| + 3 ≤ 48 * t * z := by
    rw [show 48 * t * z = 3 * log d by rw [hLz]; ring]
    rcases eq_or_ne M 0 with hM | hM
    · rw [hM, mul_zero, zero_div, log_zero, abs_zero]
      linarith
    rw [log_div (by positivity) (exp_pos _).ne', log_mul hd0.ne' hM, log_exp]
    have h1 : |log d + log M - a| ≤ log d + |log M| + a :=
      abs_le.mpr ⟨by linarith [neg_abs_le (log M)], by linarith [le_abs_self (log M)]⟩
    linarith
  rw [← htt, div_eq_mul_inv, ← exp_neg]
  refine ⟨by positivity, ?_⟩
  calc t ^ 2 * exp (-(a / 2)) * (|log (d * M / exp a)| + 3) ^ 4 * lam
      ≤ t ^ 2 * exp (-(a / 2)) * (48 * t * z) ^ 4 * lam := by gcongr
    _ ≤ 48 ^ 4 * 16 ^ 6 * 3628800 := sq_mul_exp_neg_mul_pow_le ht1 (by linarith) hz0 hz_lam hz_a

-- `V ^ (-1/4) log V`.
private theorem closing_item_d {d lam : ℝ} {h : ℕ} (hh : 1 ≤ h) (hlam : 262144 ≤ lam)
    (hd : exp (lam * h) ≤ d) :
    0 ≤ ((d / 4) ^ (1 / (h : ℝ))) ^ (-(1 / 4) : ℝ) * log ((d / 4) ^ (1 / (h : ℝ))) ∧
      ((d / 4) ^ (1 / (h : ℝ))) ^ (-(1 / 4) : ℝ) * log ((d / 4) ^ (1 / (h : ℝ))) * lam ≤ 64 := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hd0 : 0 < d := lt_of_lt_of_le (exp_pos _) hd
  have hLlam : lam * h ≤ log d := le_log_of_exp_le hd
  have hV : (d / 4) ^ (1 / (h : ℝ)) = exp ((log d - log 4) / h) := by
    rw [rpow_def_of_pos (by positivity), log_div hd0.ne' (by norm_num)]
    ring_nf
  have hlog4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hx_lo : lam ≤ 2 * ((log d - log 4) / h) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have hx0 : 0 ≤ (log d - log 4) / h := by linarith
  rw [hV, rpow_def_of_pos (exp_pos _), log_exp,
    show (log d - log 4) / h * (-(1 / 4)) = -((log d - log 4) / h / 4) by ring]
  exact ⟨by positivity, exp_neg_quarter_mul_le hx_lo (by linarith)⟩

-- `(1 + U ^ (-1/2)) ^ (2 log₂ h) - 1`.
private theorem closing_item_e {d m lam : ℝ} {h : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hmh : m ≤ √((h : ℝ) / 2) + 1) (hlam : 262144 ≤ lam) (hd : exp (lam * h) ≤ d) :
    0 ≤ (1 + ((√d / 2) ^ (1 / m)) ^ (-(1 / 2) : ℝ)) ^ (2 * logb 2 h) - 1 ∧
      ((1 + ((√d / 2) ^ (1 / m)) ^ (-(1 / 2) : ℝ)) ^ (2 * logb 2 h) - 1) * lam ≤ 294912 := by
  obtain ⟨t, a, z, ht1, htt, -, -, hU, -, -, hz0, hz_a, hz_lam, -⟩ :=
    closing_setup hh hm hmh hlam hd
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hlam0 : 0 < lam := by linarith
  rw [hU, rpow_def_of_pos (exp_pos _), log_exp]
  have hu : exp (a * (-(1 / 2))) ≤ exp (-z) := exp_le_exp.mpr (by linarith)
  set u := exp (a * (-(1 / 2))) with hu_def
  have hu0 : 0 < u := exp_pos _
  have hlb : 0 ≤ logb 2 (h : ℝ) := logb_nonneg (by norm_num) hh1
  have hs : 2 * logb 2 (h : ℝ) ≤ 6 * t ^ 2 := by rw [htt]; linarith [logb_two_add_one_le hh]
  set s := 2 * logb 2 (h : ℝ) with hs_def
  have hs0 : 0 ≤ s := by linarith
  have hus : u * s * lam ≤ 147456 := by
    calc u * s * lam ≤ exp (-z) * (6 * t ^ 2) * lam := by gcongr
      _ = 6 * (t ^ 2 * exp (-z) * lam) := by ring
      _ ≤ 6 * 24576 := by
          gcongr
          exact sq_mul_exp_neg_mul_le ht1 (by linarith) hz0 hz_lam le_rfl
      _ = 147456 := by norm_num
  have hus1 : u * s ≤ 1 := le_of_mul_le_mul_right (by linarith : u * s * lam ≤ 1 * lam) hlam0
  have hus0 : 0 ≤ u * s := by positivity
  have hup : (1 + u) ^ s ≤ exp (u * s) := by
    rw [exp_mul]
    exact rpow_le_rpow (by positivity) (by linarith [add_one_le_exp u]) hs0
  have hge : 1 ≤ (1 + u) ^ s := one_le_rpow (by linarith) hs0
  have hexp := abs_exp_sub_one_le (x := u * s) (by rw [abs_of_nonneg hus0]; exact hus1)
  rw [abs_of_nonneg hus0] at hexp
  refine ⟨by linarith, ?_⟩
  calc ((1 + u) ^ s - 1) * lam ≤ (exp (u * s) - 1) * lam := by gcongr
    _ ≤ 2 * (u * s) * lam := by gcongr; exact (le_abs_self _).trans hexp
    _ = 2 * (u * s * lam) := by ring
    _ ≤ 294912 := by linarith

-- The product and the sum over `P`.
private theorem closing_items_fg {d lam : ℝ} {h : ℕ} {P : Finset ℕ} (hh : 1 ≤ h)
    (hlam : 262144 ≤ lam) (hP : ∀ p ∈ P, p.Prime) (hcard : (P.card : ℝ) ≤ logb 2 h + 1)
    (hd : exp (lam * h) ≤ d) :
    (0 ≤ (log d)⁻¹ * log (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) ∧
      (log d)⁻¹ * log (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) * lam ≤
        3 * (-2 * log (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ)))) ∧
    (0 ≤ (log d)⁻¹ * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ∧
      ((log d)⁻¹ * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹)) * lam ≤
        3 * 4) := by
  have hlam0 : 0 < lam := by linarith
  have hLlam : lam * h ≤ log d := le_log_of_exp_le hd
  have hne : ∀ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ ≠ 0 := fun p hp => by
    have := rpow_lt_one_of_one_lt_of_neg (z := -(1 / 4))
      (show (1 : ℝ) < p by exact_mod_cast (hP p hp).one_lt) (by norm_num)
    have : 1 - (p : ℝ) ^ (-(1 / 4) : ℝ) ≠ 0 := by linarith
    positivity
  rw [log_prod hne]
  obtain ⟨h0, h1⟩ := sum_div_log_le hh hlam0 closing_C_nonneg hcard hLlam
    fun p hp => log_inv_one_sub_rpow_sq_mem (hP p hp)
  obtain ⟨h2, h3⟩ := sum_div_log_le hh hlam0 (by norm_num) hcard hLlam
    fun p hp => rpow_mul_log_div_mem (hP p hp)
  exact ⟨⟨h0, (le_div_iff₀ hlam0).mp h1⟩, h2, (le_div_iff₀ hlam0).mp h3⟩

/-- **Uniform estimates for the closing constants of Oesterlé's proof.** Let `M` be a real
number. For every `ε > 0` there is `λ₁` with the following property. Let `h ≥ 1` be an integer,
`d` a real number with `d ≥ e^{λ₁h}`, `m` a real number with `1 ≤ m ≤ √(h/2) + 1`,
`U = (√d/2)^{1/m}`, `V = (d/4)^{1/h}`, and `P` a finite set of primes with at most `log₂ h + 1`
elements. Then each of `h/U`, `(h/√U)(|log(dM/U)| + 3)⁴`, `h/√d`, `V^{-1/4} log V`,
`(1 + U^{-1/2})^{2 log₂ h} - 1`, `(log d)⁻¹ log ∏_{p ∈ P} (1 - p^{-1/4})^{-2}` and
`(log d)⁻¹ ∑_{p ∈ P} p^{-1/2} log p/(1 - p⁻¹)` has absolute value at most `ε`. So these error
terms tend to `0` as `λ → ∞`, uniformly in `d`, `h`, `m` and `P` subject to `d ≥ e^{λh}`.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, p. 319 ("on
vérifie aisément"). -/
theorem exists_closingErrorTerms_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam₁ : ℝ, ∀ (d m : ℝ) (h : ℕ) (P : Finset ℕ), 1 ≤ h → 1 ≤ m →
      m ≤ √((h : ℝ) / 2) + 1 → (∀ p ∈ P, p.Prime) →
      (P.card : ℝ) ≤ logb 2 h + 1 → exp (lam₁ * h) ≤ d →
      |h / (√d / 2) ^ (1 / m)| ≤ ε ∧
      |h / √((√d / 2) ^ (1 / m)) * (|log (d * M / (√d / 2) ^ (1 / m))| + 3) ^ 4| ≤ ε ∧
      |h / √d| ≤ ε ∧
      |((d / 4) ^ (1 / (h : ℝ))) ^ (-(1 / 4) : ℝ) * log ((d / 4) ^ (1 / (h : ℝ)))| ≤ ε ∧
      |(1 + ((√d / 2) ^ (1 / m)) ^ (-(1 / 2) : ℝ)) ^ (2 * logb 2 h) - 1| ≤ ε ∧
      |(log d)⁻¹ * log (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹)| ≤ ε ∧
      |(log d)⁻¹ * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹)| ≤ ε := by
  set C := -2 * log (1 - (2 : ℝ) ^ (-(1 / 4) : ℝ)) with hC_def
  have hC0 : 0 ≤ C := closing_C_nonneg
  set K : ℝ := 48 ^ 4 * 16 ^ 6 * 3628800 + 3 * C + 300000 with hK_def
  refine ⟨max (max 262144 (|log M| + 3)) (K / ε), ?_⟩
  intro d m h P hh hm hmh hP hcard hd
  set lam := max (max 262144 (|log M| + 3)) (K / ε) with hlam_def
  have hlam1 : 262144 ≤ lam := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlamA : |log M| + 3 ≤ lam := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKl : K ≤ ε * lam := by
    have := le_max_right (max 262144 (|log M| + 3)) (K / ε)
    rwa [← hlam_def, div_le_iff₀ hε, mul_comm] at this
  clear_value lam
  have hlam0 : 0 < lam := by linarith
  -- a bound `X λ ≤ B` with `X ≥ 0` and `B ≤ K` gives `|X| ≤ ε`
  have key : ∀ X B : ℝ, 0 ≤ X ∧ X * lam ≤ B → B ≤ K → |X| ≤ ε := by
    rintro X B ⟨hX0, hX⟩ hB
    rw [abs_of_nonneg hX0]
    exact le_of_mul_le_mul_right ((hX.trans hB).trans hKl) hlam0
  refine ⟨key _ _ (closing_items_ac hh hm hmh hlam1 hd).1 (by linarith),
    key _ _ (closing_item_b M hh hm hmh hlam1 hlamA hd) (by linarith),
    key _ _ (closing_items_ac hh hm hmh hlam1 hd).2 (by linarith),
    key _ _ (closing_item_d hh hlam1 hd) (by linarith),
    key _ _ (closing_item_e hh hm hmh hlam1 hd) (by linarith),
    key _ _ (closing_items_fg hh hlam1 hP hcard hd).1 (by linarith),
    key _ _ (closing_items_fg hh hlam1 hP hcard hd).2 (by linarith)⟩

end MetaMathlibExt
