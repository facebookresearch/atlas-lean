/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.IntervalCases

/-!
# A sine series solution of y'' + 2y = g

If $|a_n|\le C/n^\alpha$ with $\alpha>1$, the sine series $g=\sum a_n\sin(nx)$ is continuous.
Dividing the coefficients by $2-n^2$, which never vanishes, gives a sine series whose first two
termwise derivatives are dominated by multiples of $|a_n|$; it is twice continuously
differentiable and solves $y''+2y=g$.
-/

public section

open Real
open scoped ContDiff

namespace FourierSineODE

variable {a : ℕ → ℝ} {C α : ℝ}

private theorem summable_abs (hα : 1 < α) (ha : ∀ n : ℕ, 1 ≤ n → |a n| ≤ C / (n : ℝ) ^ α) :
    Summable fun n ↦ |a n| := by
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow_inv.mpr hα).mul_left C) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, abs_abs, ← div_eq_mul_inv]
  exact ha n hn

private theorem two_sub_sq_ne_zero (n : ℕ) : (2 : ℝ) - (n : ℝ) ^ 2 ≠ 0 := by
  intro h
  have h2 : ((n : ℝ)) ^ 2 = 2 := by linarith
  have h3 : n ^ 2 = 2 := by exact_mod_cast h2
  have : n ≤ 1 := by nlinarith
  interval_cases n <;> omega

/-- `|n ^ k / (2 - n ^ 2)| ≤ 2` for `k ≤ 2`. -/
private theorem abs_pow_div_le (n : ℕ) {k : ℕ} (hk : k ≤ 2) :
    |(n : ℝ) ^ k / (2 - (n : ℝ) ^ 2)| ≤ 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> interval_cases k <;> norm_num
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hden : 0 < (n : ℝ) ^ 2 - 2 := by nlinarith
    rw [abs_div, abs_of_nonneg (by positivity), abs_sub_comm, abs_of_pos hden,
      div_le_iff₀ hden]
    have : (n : ℝ) ^ k ≤ (n : ℝ) ^ 2 := pow_le_pow_right₀ (by linarith) hk
    nlinarith

/-- **A sine series with polynomially decaying coefficients is continuous.** Let $C$ be real,
$\alpha>1$, and $(a_n)_{n\ge1}$ real with $|a_n|\le C/n^\alpha$ for all $n\ge1$. Then
$g(x)=\sum_{n\ge1}a_n\sin(nx)$ converges for every $x$ and defines a continuous function.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, Exercise 11.8.7(a), p. 206,
https://www.jirka.org/ra/; the sum is indexed over all natural numbers, the term $n=0$ being
zero. -/
theorem continuous_sine_series (hα : 1 < α) (ha : ∀ n : ℕ, 1 ≤ n → |a n| ≤ C / (n : ℝ) ^ α) :
    Continuous fun x ↦ ∑' n : ℕ, a n * sin (n * x) :=
  continuous_tsum (fun n ↦ by fun_prop) (summable_abs hα ha) fun n x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-- **The sine series solution of y'' + 2y = g.** Let $C$ be real, $\alpha>1$, and
$(a_n)_{n\ge1}$ real with $|a_n|\le C/n^\alpha$ for all $n\ge1$, and let
$g(x)=\sum_{n\ge1}a_n\sin(nx)$. Put $b_n=a_n/(2-n^2)$ and $y(x)=\sum_{n\ge1}b_n\sin(nx)$. Then
$y$ is twice continuously differentiable and $y''(x)+2y(x)=g(x)$ for every real $x$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, Exercise 11.8.7(b)–(c), p. 206,
https://www.jirka.org/ra/; the coefficients $b_n$ are the formal solution asked for in (b), and
the sums are indexed over all natural numbers, the terms $n=0$ being zero. -/
theorem contDiff_and_solves_sine_series (hα : 1 < α)
    (ha : ∀ n : ℕ, 1 ≤ n → |a n| ≤ C / (n : ℝ) ^ α) :
    ContDiff ℝ 2 (fun x ↦ ∑' n : ℕ, a n / (2 - (n : ℝ) ^ 2) * sin (n * x)) ∧
      ∀ x, deriv (deriv fun x ↦ ∑' n : ℕ, a n / (2 - (n : ℝ) ^ 2) * sin (n * x)) x +
        2 * ∑' n : ℕ, a n / (2 - (n : ℝ) ^ 2) * sin (n * x) = ∑' n : ℕ, a n * sin (n * x) := by
  set b : ℕ → ℝ := fun n ↦ a n / (2 - (n : ℝ) ^ 2) with hb
  have hA := summable_abs hα ha
  have hu : Summable fun n ↦ 2 * |a n| := hA.mul_left 2
  -- coefficient bounds `|n ^ k * b n| ≤ 2 |a n|` for `k ≤ 2`
  have hbound : ∀ (k : ℕ), k ≤ 2 → ∀ n : ℕ, |(n : ℝ) ^ k * b n| ≤ 2 * |a n| := by
    intro k hk n
    rw [hb, show (n : ℝ) ^ k * (a n / (2 - (n : ℝ) ^ 2)) =
      a n * ((n : ℝ) ^ k / (2 - (n : ℝ) ^ 2)) by ring, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (abs_pow_div_le n hk) (abs_nonneg _)
  set y : ℝ → ℝ := fun x ↦ ∑' n : ℕ, b n * sin (n * x) with hy
  set y1 : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (n * b n) * cos (n * x) with hy1
  set y2 : ℝ → ℝ := fun x ↦ ∑' n : ℕ, -((n : ℝ) ^ 2 * b n) * sin (n * x) with hy2
  have hd0 : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x ↦ b n * sin (n * x))
      ((n * b n) * cos (n * x)) x := by
    intro n x
    have := ((hasDerivAt_id x).const_mul (n : ℝ)).sin.const_mul (b n)
    convert this using 1
    · simp only [id_eq]
    · simp only [id_eq]; ring
  have hd1 : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x ↦ (n * b n) * cos (n * x))
      (-((n : ℝ) ^ 2 * b n) * sin (n * x)) x := by
    intro n x
    have := ((hasDerivAt_id x).const_mul (n : ℝ)).cos.const_mul ((n : ℝ) * b n)
    convert this using 1
    · simp only [id_eq]
    · simp only [id_eq]; ring
  have hsum0 : ∀ x, Summable fun n : ℕ ↦ b n * sin (n * x) := fun x ↦
    Summable.of_norm_bounded hu fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have := hbound 0 (by norm_num) n
      rw [pow_zero, one_mul] at this
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans this
  have hsum1 : ∀ x, Summable fun n : ℕ ↦ (n * b n) * cos (n * x) := fun x ↦
    Summable.of_norm_bounded hu fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have := hbound 1 (by norm_num) n
      rw [pow_one] at this
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans this
  have hder0 : ∀ x, HasDerivAt y (y1 x) x := fun x ↦
    hasDerivAt_tsum hu hd0 (fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have := hbound 1 (by norm_num) n
      rw [pow_one] at this
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans this)
      (hsum0 0) x
  have hder1 : ∀ x, HasDerivAt y1 (y2 x) x := fun x ↦
    hasDerivAt_tsum hu hd1 (fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
        (hbound 2 le_rfl n))
      (hsum1 0) x
  have hy2c : Continuous y2 :=
    continuous_tsum (fun n ↦ by fun_prop) hu fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
        (hbound 2 le_rfl n)
  have hdy : deriv y = y1 := funext fun x ↦ (hder0 x).deriv
  have hdy1 : deriv y1 = y2 := funext fun x ↦ (hder1 x).deriv
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hder0 x).differentiableAt, by simp, ?_⟩
    rw [hdy, contDiff_one_iff_deriv, hdy1]
    exact ⟨fun x ↦ (hder1 x).differentiableAt, hy2c⟩
  · change deriv (deriv y) x + 2 * y x = _
    rw [hdy, hdy1]
    change ∑' n : ℕ, -((n : ℝ) ^ 2 * b n) * sin (n * x) +
      2 * ∑' n : ℕ, b n * sin (n * x) = _
    rw [← tsum_mul_left, ← Summable.tsum_add]
    · refine tsum_congr fun n ↦ ?_
      rw [hb]
      field_simp [two_sub_sq_ne_zero n]
      ring
    · exact Summable.of_norm_bounded hu fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
          (hbound 2 le_rfl n)
    · exact (hsum0 x).mul_left 2

end FourierSineODE
