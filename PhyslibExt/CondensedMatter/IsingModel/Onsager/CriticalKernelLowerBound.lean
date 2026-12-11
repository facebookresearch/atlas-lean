/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!

# A logarithmic lower bound for the critical kernel

For `0 < b ≤ 1`, the double integral over `[-π, π]²` of `b / (2 - cos k₁ - cos k₂ + b)` is at
least `(b / 2) (log π - (log b) / 2)`, so it decays no faster than `b |log b| / 4` as `b → 0⁺`.

## i. Overview

Write `w(k₁, k₂) = 2 - cos k₁ - cos k₂ ≥ 0` and `s = √b ∈ (0, 1]`. The integrand is continuous and
positive, so shrinking the domain only lowers the integral: the outer integral is restricted to
`[s, π]` and, for each such `k₁`, the inner integral to `[0, k₁]`. There `1 - cos x ≤ x² / 2`
gives `w ≤ k₁²` and `b = s² ≤ k₁²`, so the integrand is at least `b / (2 k₁²)` and the inner
integral at least `b / (2 k₁)`. Integrating `b / (2 k₁)` over `[s, π]` gives
`(b / 2) (log π - log s) = (b / 2) (log π - (log b) / 2)`.

## ii. Key results

- `ons_criticalKernel_continuous` : the kernel is continuous
- `ons_criticalKernel_integral_ge` : the logarithmic lower bound on the double integral

## iii. Table of contents

- A. The integrand
- B. The inner integral
- C. The double integral

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117-149

-/

@[expose] public section

open scoped Real
open Set

namespace StatMech.Onsager

/-! ## A. The integrand -/

/-- For $b > 0$ and all real $k_1, k_2$, the denominator $2 - \cos k_1 - \cos k_2 + b$ of the
critical kernel is positive. -/
lemma ons_criticalKernel_den_pos (b : ℝ) (hb : 0 < b) (k₁ k₂ : ℝ) :
    0 < 2 - Real.cos k₁ - Real.cos k₂ + b := by
  have h1 := Real.cos_le_one k₁
  have h2 := Real.cos_le_one k₂
  linarith

/-- For $b > 0$, the critical kernel $(k_1, k_2) \mapsto b / (2 - \cos k_1 - \cos k_2 + b)$ is
jointly continuous on $\mathbb{R}^2$. -/
lemma ons_criticalKernel_continuous (b : ℝ) (hb : 0 < b) :
    Continuous fun p : ℝ × ℝ => b / (2 - Real.cos p.1 - Real.cos p.2 + b) :=
  continuous_const.div (by fun_prop) fun p => (ons_criticalKernel_den_pos b hb p.1 p.2).ne'

private lemma ons_kernel_pos (b : ℝ) (hb : 0 < b) (k₁ k₂ : ℝ) :
    0 < b / (2 - Real.cos k₁ - Real.cos k₂ + b) :=
  div_pos hb (ons_criticalKernel_den_pos b hb k₁ k₂)

/-- Near the origin the kernel is at least `b / (2 k₁²)`, when `b ≤ k₁²` and `0 ≤ k₂ ≤ k₁`. -/
private lemma ons_kernel_ge_of_le (b : ℝ) (hb : 0 < b) {k₁ k₂ : ℝ} (hbk : b ≤ k₁ ^ 2)
    (hk₂ : 0 ≤ k₂) (hk₂k₁ : k₂ ≤ k₁) :
    b / (2 * k₁ ^ 2) ≤ b / (2 - Real.cos k₁ - Real.cos k₂ + b) := by
  have c1 := Real.one_sub_sq_div_two_le_cos (x := k₁)
  have c2 := Real.one_sub_sq_div_two_le_cos (x := k₂)
  have hsq : k₂ ^ 2 ≤ k₁ ^ 2 := pow_le_pow_left₀ hk₂ hk₂k₁ 2
  apply div_le_div_of_nonneg_left hb.le (ons_criticalKernel_den_pos b hb k₁ k₂)
  linarith

/-! ## B. The inner integral -/

/-- For `√b ≤ k₁ ≤ π`, the inner integral is at least `b / (2 k₁)`. -/
private lemma ons_inner_integral_ge (b : ℝ) (hb : 0 < b) {k₁ : ℝ} (hs : √b ≤ k₁)
    (hk₁ : k₁ ≤ π) :
    b / (2 * k₁) ≤ ∫ k₂ in (-π)..π, b / (2 - Real.cos k₁ - Real.cos k₂ + b) := by
  have hs0 : 0 < √b := Real.sqrt_pos.mpr hb
  have hk₁0 : 0 < k₁ := hs0.trans_le hs
  have hbk : b ≤ k₁ ^ 2 := by
    have := pow_le_pow_left₀ hs0.le hs 2
    rwa [Real.sq_sqrt hb.le] at this
  have hcont := (ons_criticalKernel_continuous b hb).comp (Continuous.prodMk_right k₁)
  calc b / (2 * k₁) = ∫ _ in (0 : ℝ)..k₁, b / (2 * k₁ ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring
    _ ≤ ∫ k₂ in (0 : ℝ)..k₁, b / (2 - Real.cos k₁ - Real.cos k₂ + b) := by
        apply intervalIntegral.integral_mono_on hk₁0.le intervalIntegrable_const
          (hcont.intervalIntegrable _ _)
        intro k₂ hk₂
        exact ons_kernel_ge_of_le b hb hbk hk₂.1 hk₂.2
    _ ≤ ∫ k₂ in (-π)..π, b / (2 - Real.cos k₁ - Real.cos k₂ + b) := by
        apply intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) hk₁0.le hk₁
          (Filter.Eventually.of_forall fun k₂ => (ons_kernel_pos b hb k₁ k₂).le)
          (hcont.intervalIntegrable _ _)

/-! ## C. The double integral -/

/-- For $0 < b \le 1$, the double integral over $[-\pi, \pi]^2$ of
$b / (2 - \cos k_1 - \cos k_2 + b)$ is at least $(b / 2)(\log \pi - (\log b) / 2)$. -/
lemma ons_criticalKernel_integral_ge (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    b / 2 * (Real.log π - Real.log b / 2) ≤
      ∫ k₁ in (-π)..π, ∫ k₂ in (-π)..π, b / (2 - Real.cos k₁ - Real.cos k₂ + b) := by
  set s := √b with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.mpr hb
  have hs1 : s ≤ 1 := by
    rw [hs_def, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb1
  have hsπ : s ≤ π := by linarith [Real.two_le_pi]
  set G : ℝ → ℝ := fun k₁ => ∫ k₂ in (-π)..π, b / (2 - Real.cos k₁ - Real.cos k₂ + b)
  have hGcont : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (ons_criticalKernel_continuous b hb) _ _
  have hGnonneg : ∀ k₁, 0 ≤ G k₁ := fun k₁ =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      fun k₂ _ => (ons_kernel_pos b hb k₁ k₂).le
  have hlog : b / 2 * (Real.log π - Real.log b / 2) = ∫ k in s..π, b / (2 * k) := by
    have h : ∀ k : ℝ, b / (2 * k) = b / 2 * k⁻¹ := fun k => by ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs0 Real.pi_pos,
      Real.log_div Real.pi_pos.ne' hs0.ne', hs_def, Real.log_sqrt hb.le]
  rw [hlog]
  calc ∫ k in s..π, b / (2 * k) ≤ ∫ k in s..π, G k := by
        apply intervalIntegral.integral_mono_on hsπ _ (hGcont.intervalIntegrable _ _)
        · intro k hk
          exact ons_inner_integral_ge b hb hk.1 hk.2
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hsπ]
          exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun k hk =>
            (mul_pos two_pos (hs0.trans_le hk.1)).ne'
    _ ≤ ∫ k in (-π)..π, G k :=
        intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) hsπ le_rfl
          (Filter.Eventually.of_forall hGnonneg) (hGcont.intervalIntegrable _ _)

end StatMech.Onsager
