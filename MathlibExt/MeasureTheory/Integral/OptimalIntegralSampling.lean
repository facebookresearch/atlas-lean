/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! # The error of a prescribed one-sample integration rule -/

public section

open Set Metric MeasureTheory

namespace intervalIntegral

private lemma one_site_radius {a b c : ℝ} (hc : c ∈ Icc a b) :
    (∫ x in a..b, dist x c) = (b - a) ^ 2 / 4 + (c - (a + b) / 2) ^ 2 := by
  have h : Continuous (fun x : ℝ => dist x c) := continuous_id.dist continuous_const
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable a c) (h.intervalIntegrable c b)]
  have hl := integral_pow_abs_sub_uIoc (a := c) (b := a) (n := 1)
  have hr := integral_pow_abs_sub_uIoc (a := c) (b := b) (n := 1)
  rw [uIoc_of_ge hc.1] at hl; rw [uIoc_of_le hc.2] at hr
  simp only [integral_of_le hc.1, integral_of_le hc.2, Real.dist_eq]
  norm_num only [pow_one, Nat.cast_one, Nat.reduceAdd] at hl hr
  rw [hl, hr, sq_abs, sq_abs]; ring

/-- **Exact error criterion for any one-sample integration rule.** Fix $a\le c\le b$ and write
$R=(b-a)^2/4+(c-(a+b)/2)^2$. Let $A:\mathbb R\to\mathbb R$ be any rule and $e\in\mathbb R$.
Its estimate $A(f(c))$ differs from $\int_a^b f$ by at most $e$ for every real 1-Lipschitz
function $f$ on $[a,b]$ if and only if $|(b-a)v-A(v)|+R\le e$ for every real $v$.

Source: proved here. -/
theorem one_sample_integral_error_iff {a b c e : ℝ} (hc : c ∈ Icc a b) (A : ℝ → ℝ) :
    (∀ f : ℝ → ℝ, LipschitzOnWith 1 f (Icc a b) → |(∫ x in a..b, f x) - A (f c)| ≤ e) ↔
      ∀ v : ℝ, |(b - a) * v - A v| + ((b - a) ^ 2 / 4 + (c - (a + b) / 2) ^ 2) ≤ e := by
  let d (x : ℝ) := dist x c
  have hL : LipschitzWith 1 d := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [d, Real.dist_eq] using abs_dist_sub_le x y c
  have hd : d c = 0 := dist_self c
  have hab := hc.1.trans hc.2
  rw [← one_site_radius hc]
  constructor
  · intro h v
    have hp : LipschitzWith 1 (fun x => v + d x) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
      simpa only [dist_add_left] using hL.dist_le_mul x y
    have hm : LipschitzWith 1 (fun x => v - d x) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
      simpa only [sub_eq_add_neg, dist_add_left, dist_neg_neg] using hL.dist_le_mul x y
    have h₁ := h _ hp.lipschitzOnWith
    have h₂ := h _ hm.lipschitzOnWith
    simp only [hd, add_zero, sub_zero, integral_add (continuous_const.intervalIntegrable _ _)
      (hL.continuous.intervalIntegrable _ _), integral_sub (continuous_const.intervalIntegrable _ _)
      (hL.continuous.intervalIntegrable _ _), integral_const, smul_eq_mul] at h₁ h₂
    change |(b - a) * v - A v| + (∫ x in a..b, d x) ≤ e
    rcases le_total (A v) ((b - a) * v) with hv | hv
    · rw [abs_of_nonneg (sub_nonneg.mpr hv)]; linarith [(abs_le.mp h₁).2]
    · rw [abs_of_nonpos (sub_nonpos.mpr hv)]; linarith [(abs_le.mp h₂).1]
  · intro h f hf
    have he : |(∫ x in a..b, f x) - (b - a) * f c| ≤ ∫ x in a..b, d x := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const, ← integral_sub
        (hf.continuousOn.intervalIntegrable_of_Icc hab) (continuous_const.intervalIntegrable _ _)]
      refine (abs_integral_le_integral_abs hab).trans (integral_mono_on hab
        ((hf.continuousOn.sub continuousOn_const).abs.intervalIntegrable_of_Icc hab)
        (hL.continuous.intervalIntegrable _ _) ?_)
      intro x hx
      simpa only [d, Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x hx c hc
    calc
      _ ≤ |(∫ x in a..b, f x) - (b - a) * f c| + |(b - a) * f c - A (f c)| := by
        simpa only [Real.dist_eq] using dist_triangle (∫ x in a..b, f x) ((b - a) * f c) (A (f c))
      _ ≤ _ := by linarith [h (f c)]

end intervalIntegral
