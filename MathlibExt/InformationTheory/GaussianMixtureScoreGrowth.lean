/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
public import MathlibExt.Probability.Statistics.Tweedie

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace InformationTheory

noncomputable section

-- Integrate the one-crossing inequality at the unweighted mean radius.
private lemma mean_radius_tilt {g : Measure ℝ} [IsProbabilityMeasure g]
    (D W K : ℝ → ℝ) (hD₀ : ∀ t, 0 ≤ D t)
    (hD : Integrable D g) (hW : Integrable W g)
    (hDW : Integrable (fun t => D t * W t) g)
    (hw : ∀ t, W t = K (D t))
    (hanti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → K b ≤ K a) :
    (∫ t, D t * W t ∂g) ≤ (∫ t, D t ∂g) * ∫ t, W t ∂g := by
  let r := ∫ t, D t ∂g
  have hr : 0 ≤ r := integral_nonneg hD₀
  have hpoint (t : ℝ) :
      D t * W t ≤ r * W t + K r * (D t-r) := by
    have hcross : (D t-r) * (W t-K r) ≤ 0 := by
      rw [hw t]
      rcases le_total (D t) r with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
          (sub_nonneg.mpr (hanti (hD₀ t) h))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
          (sub_nonpos.mpr (hanti hr h))
    linarith only [hcross]
  have hcenter : Integrable (fun t => D t - r) g :=
    hD.sub (integrable_const r)
  calc
    _ ≤ ∫ t, r * W t + K r * (D t-r) ∂g :=
      integral_mono hDW ((hW.const_mul r).add (hcenter.const_mul (K r))) hpoint
    _ = r * ∫ t, W t ∂g := by
      rw [integral_add (hW.const_mul r) (hcenter.const_mul (K r)),
        integral_const_mul, integral_const_mul, integral_sub hD (integrable_const r)]
      simp [r]

/-- **Pointwise score growth after scalar Gaussian smoothing.**
Let a real
prior have a finite first absolute moment and let the noise variance be
positive. At every observation, the absolute logarithmic derivative of the
mixture density is bounded by the prior's expected distance to that
observation divided by the variance. In particular, its growth is at most
linear in the absolute observation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§3.7, Lemma 3.15(1), (3.27)–(3.28), p. 60, for the Gaussian score identity
and a linear-growth estimate in Euclidean space. The scalar distance bound
and the resulting coefficients of one are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_mixture_score_growth (g : Measure ℝ) [IsProbabilityMeasure g]
    (hg : Integrable (fun t : ℝ => t) g) (v : ℝ≥0) [NeZero v] (y : ℝ) :
    |deriv (fun z => log (gaussianMixtureDensity g v z)) y| ≤
        (∫ t, |t-y| ∂g) / (v:ℝ) ∧
      (∫ t, |t-y| ∂g) / (v:ℝ) ≤ (|y| + ∫ t, |t| ∂g) / (v:ℝ) := by
  have hv : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne v))
  let D : ℝ → ℝ := fun t => |t-y|
  let W : ℝ → ℝ := fun t => gaussianPDFReal t v y
  let c : ℝ := (sqrt (2*π*(v:ℝ)))⁻¹
  let K : ℝ → ℝ := fun s => c * exp (-s^2/(2*(v:ℝ)))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD₀ (t : ℝ) : 0 ≤ D t := abs_nonneg _
  have hW₀ (t : ℝ) : 0 ≤ W t := gaussianPDFReal_nonneg _ _ _
  have hform (t : ℝ) : W t = K (D t) := by
    dsimp only [W, K, D, c]
    simp only [gaussianPDFReal_def, sq_abs]
    rw [show (y-t)^2 = (t-y)^2 by ring]
  have hanti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : K b ≤ K a := by
    apply mul_le_mul_of_nonneg_left _ hc
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ ha hab 2))
      (by positivity)
  have hWle (t : ℝ) : W t ≤ c := by
    rw [hform t]
    have h := hanti (a := 0) (b := D t) le_rfl (hD₀ t)
    simpa only [K, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, exp_zero,
      mul_one] using h
  have hD : Integrable D g := by
    have h : Integrable (fun t : ℝ => t-y) g := hg.sub (integrable_const y)
    simpa only [D, Real.norm_eq_abs] using h.norm
  have hDc : Continuous D := by dsimp [D]; fun_prop
  have hWc : Continuous W := by dsimp [W, gaussianPDFReal]; fun_prop
  have hW : Integrable W g := by
    apply (integrable_const (μ := g) c).mono' hWc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW₀ t)]
      exact hWle t
  have hDW : Integrable (fun t => D t * W t) g := by
    apply (hD.mul_const c).mono' (hDc.mul hWc).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (hD₀ t) (hW₀ t))]
      exact mul_le_mul_of_nonneg_left (hWle t) (hD₀ t)
  have htilt := mean_radius_tilt D W K hD₀ hD hW hDW hform
    (fun ha hab => hanti ha hab)
  have hf := gaussianMixtureDensity_pos g (v := v) y
  constructor
  · rw [((hasDerivAt_gaussianMixtureDensity g (v := v) y).log hf.ne').deriv,
      abs_div, abs_of_pos hf]
    apply (div_le_iff₀ hf).2
    calc
      |∫ t, (t-y)/(v:ℝ) * gaussianPDFReal t v y ∂g| ≤
          ∫ t, |(t-y)/(v:ℝ) * W t| ∂g := by
        simpa only [Real.norm_eq_abs, W] using
          (norm_integral_le_integral_norm (μ := g)
            (fun t : ℝ => (t-y)/(v:ℝ) * gaussianPDFReal t v y))
      _ = (∫ t, D t * W t ∂g) / (v:ℝ) := by
        rw [← integral_div]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by
          dsimp only
          rw [abs_mul, abs_div, abs_of_pos hv, abs_of_nonneg (hW₀ t)]
          dsimp only [D]
          ring
      _ ≤ ((∫ t, D t ∂g) * ∫ t, W t ∂g) / (v:ℝ) :=
        div_le_div_of_nonneg_right htilt hv.le
      _ = _ := by
        change ((∫ t, D t ∂g) * ∫ t, W t ∂g) / (v:ℝ) =
          ((∫ t, D t ∂g) / (v:ℝ)) * ∫ t, W t ∂g
        ring
  · apply div_le_div_of_nonneg_right _ hv.le
    have ha : Integrable (fun t : ℝ => |t|) g := by
      simpa only [Real.norm_eq_abs] using hg.norm
    calc
      _ ≤ ∫ t, |t| + |y| ∂g := integral_mono hD (ha.add (integrable_const _))
        (fun t => abs_sub t y)
      _ = _ := by rw [integral_add ha (integrable_const _)]; simp [add_comm]

end
end InformationTheory
