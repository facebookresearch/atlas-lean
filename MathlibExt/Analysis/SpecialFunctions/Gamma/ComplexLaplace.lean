/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Laplace–Mellin Gamma integral

For complex parameters `a` and `z` in the open right half-plane (`0 < a.re` and `0 < z.re`),
`∫_{t > 0} t^{a - 1} exp(-z t) dt = z^{-a} Γ(a)`.

## Main results

* `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`: extends
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi` from positive real scaling `r > 0` to any complex
  parameter `z` with `0 < z.re` via differentiation under the integral sign and analytic
  continuation on the open right half-plane.

Source: NIST Digital Library of Mathematical Functions (DLMF), §5.9, Eq. 5.9.1,
https://dlmf.nist.gov/5.9.
-/

open Filter MeasureTheory Set Topology

namespace Complex

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(c * t))) (Ioi 0) := by
  have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (s - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hs
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ (s - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ => Real.exp (-u) * u ^ (s - 1))
      0 hc).mpr (by simpa [mul_zero] using hG)
  refine (hcomp.const_mul (c ^ (1 - s))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mem_Ioi] at ht
  rw [Real.mul_rpow hc.le ht.le]
  have hpow : c ^ (1 - s) * c ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hc, show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero]
  calc
    c ^ (1 - s) * (Real.exp (-(c * t)) * (c ^ (s - 1) * t ^ (s - 1)))
        = (c ^ (1 - s) * c ^ (s - 1)) * (t ^ (s - 1) * Real.exp (-(c * t))) := by ring
    _ = t ^ (s - 1) * Real.exp (-(c * t)) := by rw [hpow, one_mul]

/-- Bochner integrability of `t ↦ t^{a - 1} exp(-z t)` on `(0, ∞)` for `0 < a.re` and
`0 < z.re`. -/
public lemma integrableOn_cpow_mul_exp_neg_mul_Ioi {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(z * (t : ℂ)))) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(z * (t : ℂ))))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · intro t ht
      rw [mem_Ioi] at ht
      have hcp : ContinuousAt (fun w : ℂ => w ^ (a - 1)) (t : ℂ) :=
        continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)
      exact (hcp.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).continuousOn
  have hdom : IntegrableOn (fun t : ℝ => t ^ (a.re - 1) * Real.exp (-(z.re * t))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi ha hz
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mem_Ioi] at ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht _, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, le_refl]

private lemma re_ge_of_mem_ball {w w₀ : ℂ} {r : ℝ} (hw : w ∈ Metric.ball w₀ r) :
    w₀.re - r ≤ w.re := by
  have hdist : |w.re - w₀.re| < r :=
    lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - w₀)) (mem_ball_iff_norm.mp hw)
  linarith [(abs_lt.mp hdist).1]

private lemma hasDerivAt_laplaceGamma {a w₀ : ℂ} (ha : 0 < a.re) (hw₀ : 0 < w₀.re) :
    HasDerivAt
      (fun w : ℂ => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * Complex.exp (-(w * (t : ℂ))))
      (∫ t : ℝ in Ioi 0,
        (t : ℂ) ^ (a - 1) * (Complex.exp (-(w₀ * (t : ℂ))) * (-(t : ℂ)))) w₀ := by
  set r : ℝ := w₀.re / 2
  have hr : 0 < r := half_pos hw₀
  set s : Set ℂ := Metric.ball w₀ r
  have hs : s ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hr
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(w * (t : ℂ))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hs] with w hw
    have hre : 0 < w.re := by
      have hge := re_ge_of_mem_ball (w := w) (w₀ := w₀) (r := r) hw
      have hsub : w₀.re - r = r := by simp [r]; ring
      linarith
    exact (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hre).1
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (a - 1) * (Complex.exp (-(w₀ * (t : ℂ))) * (-(t : ℂ))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · intro t ht
      rw [mem_Ioi] at ht
      have hcp : ContinuousAt (fun w : ℂ => w ^ (a - 1)) (t : ℂ) :=
        continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)
      exact (hcp.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · exact ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
        Complex.continuous_ofReal.neg).continuousOn
  have hbound_int : Integrable (fun t : ℝ => t ^ a.re * Real.exp (-(r * t)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h : IntegrableOn (fun t : ℝ => t ^ ((a.re + 1) - 1) * Real.exp (-(r * t))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr
    simpa [IntegrableOn, add_sub_cancel_right] using h
  have h_bound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ s,
      ‖(t : ℂ) ^ (a - 1) * (Complex.exp (-(w * (t : ℂ))) * (-(t : ℂ)))‖ ≤
        t ^ a.re * Real.exp (-(r * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    rw [mem_Ioi] at ht
    have hre : r ≤ w.re := by
      have hge := re_ge_of_mem_ball (w := w) (w₀ := w₀) (r := r) hw
      have hsub : w₀.re - r = r := by simp [r]; ring
      linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht _,
      Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ht.le]
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hpow : t ^ (a.re - 1) * t = t ^ a.re := by
      rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    have hexp : Real.exp (-(w.re * t)) ≤ Real.exp (-(r * t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      t ^ (a.re - 1) * (Real.exp (-(w.re * t)) * t)
          = (t ^ (a.re - 1) * t) * Real.exp (-(w.re * t)) := by ring
      _ = t ^ a.re * Real.exp (-(w.re * t)) := by rw [hpow]
      _ ≤ t ^ a.re * Real.exp (-(r * t)) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.le _)
  have h_diff : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ s,
      HasDerivAt (fun w' : ℂ => (t : ℂ) ^ (a - 1) * Complex.exp (-(w' * (t : ℂ))))
        ((t : ℂ) ^ (a - 1) * (Complex.exp (-(w * (t : ℂ))) * (-(t : ℂ)))) w := by
    filter_upwards with t w _
    have h1 : HasDerivAt (fun w' : ℂ => -(w' * (t : ℂ))) (-(t : ℂ)) w := by
      have hm : HasDerivAt (fun w' : ℂ => (-(t : ℂ)) * w') ((-(t : ℂ)) * 1) w :=
        (hasDerivAt_id w).const_mul (-(t : ℂ))
      have heq : (fun w' : ℂ => (-(t : ℂ)) * w') = fun w' : ℂ => -(w' * (t : ℂ)) := by
        funext w'; ring
      rw [heq, mul_one] at hm
      exact hm
    exact (h1.cexp).const_mul ((t : ℂ) ^ (a - 1))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hw₀) hF'_meas h_bound hbound_int h_diff).2

/-- **Complex Laplace–Mellin Gamma integral.**

For complex parameters `a` and `z` in the open right half-plane (`0 < a.re` and `0 < z.re`),
`∫_{t > 0} t^{a - 1} exp(-z t) dt = z^{-a} Γ(a)`, where `z^{-a} = exp(-a log z)` uses the
principal complex logarithm on `0 < z.re`.

Source: NIST Digital Library of Mathematical Functions (DLMF), §5.9, Eq. 5.9.1,
https://dlmf.nist.gov/5.9. -/
public theorem integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos {a z : ℂ}
    (ha : 0 < a.re) (hz : 0 < z.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * Complex.exp (-(z * (t : ℂ))) =
      z ^ (-a) * Complex.Gamma a := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * Complex.exp (-(w * (t : ℂ)))
  let G : ℂ → ℂ := fun w => w ^ (-a) * Complex.Gamma a
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy p q hp hq hpq
    change 0 < x.re at hx
    change 0 < y.re at hy
    change 0 < (p • x + q • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have hq1 : q = 1 := by linarith
      rw [hq1]; linarith
    · have h1 : 0 < p * x.re := mul_pos hp' hx
      have h2 : 0 ≤ q * y.re := mul_nonneg hq (le_of_lt hy)
      linarith
  have hF_diff : DifferentiableOn ℂ F U := fun w hw =>
    (hasDerivAt_laplaceGamma ha hw).differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun w hw => by
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hexp : HasDerivAt (fun u : ℂ => Complex.exp (Complex.log u * (-a)))
        (Complex.exp (Complex.log w * (-a)) * (w⁻¹ * (-a))) w :=
      ((Complex.hasDerivAt_log hslit).mul_const (-a)).cexp
    have hcp : HasDerivAt (fun u : ℂ => u ^ (-a))
        (Complex.exp (Complex.log w * (-a)) * (w⁻¹ * (-a))) w := by
      refine hexp.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hw] with u hu
      change 0 < u.re at hu
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, Complex.zero_re] at hu; exact lt_irrefl 0 hu
      exact Complex.cpow_def_of_ne_zero hu0 (-a)
    exact (hcp.mul_const (Complex.Gamma a)).differentiableAt.differentiableWithinAt
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := by
    intro r hr
    change ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) =
      (r : ℂ) ^ (-a) * Complex.Gamma a
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr]
    congr 1
    rw [one_div, Complex.inv_cpow_ofReal_nonneg hr.le a, Complex.cpow_neg]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    let u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hu_tendsto : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hc : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
            (𝓝 ((1 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h0
        simpa only [u, Complex.ofReal_one] using hc
      · simp only [u, mem_compl_iff, mem_singleton_iff]
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact hu_tendsto.frequently (Frequently.of_forall fun n => hreal _ (by positivity))
  have h1 : (1 : ℂ) ∈ U := by change 0 < (1 : ℂ).re; norm_num
  exact (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hU_open) hU_conv.isPreconnected h1 hfreq hz

end Complex
