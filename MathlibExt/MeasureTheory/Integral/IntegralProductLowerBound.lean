/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lower bounds for a product of integrals

When the pointwise product is at least one, Cauchy–Schwarz applied to the square roots gives
a bound that also makes sense for infinite mass or infinite integrals. For integrable real
functions on a probability space, equality forces both functions to be constant almost everywhere.
-/

public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **The product of the two integrals is at least the square of the total mass.**
For almost everywhere measurable $f,g:X\to[0,\infty]$ on a measure space, suppose $fg\ge1$
almost everywhere. Then $\mu(X)^2\le(\int f\,d\mu)(\int g\,d\mu)$, with extended nonnegative
integrals. In particular the estimate does not need finite total mass or integrable factors.

Source: derived here for an arbitrary measure using Cauchy–Schwarz on the square roots. The
probability case is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §15.5, Exercise 15.16, p. 157, https://bass.math.uconn.edu/. The hint
on p. 442 uses Jensen's inequality for the reciprocal after regularization. -/
theorem measure_univ_sq_le_mul_lintegral {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hfg : ∀ᵐ x ∂μ, 1 ≤ f x * g x) :
    (μ univ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have he (a b : ℝ≥0∞) := ENNReal.mul_rpow_of_nonneg a b (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hroot : μ univ ≤ ((∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ) ^ (1 / 2 : ℝ) := calc
    _ = ∫⁻ _ : X, 1 ∂μ := lintegral_one.symm
    _ ≤ ∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfg] with x hx
      rw [← he]
      simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hx (by norm_num : 0 ≤ (1 / 2 : ℝ))
    _ ≤ _ := by
      rw [he]
      exact ENNReal.lintegral_mul_norm_pow_le hf hg (by norm_num) (by norm_num) (by norm_num)
  have hs := ENNReal.rpow_le_rpow hroot (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at hs

/-- **A pointwise product lower bound of one passes to the integrals on a probability space.**
Let $f$ and $g$ be nonnegative measurable functions under a probability measure. If
$f(x)g(x)\ge1$ almost everywhere, then $(\int f\,d\mu)(\int g\,d\mu)\ge1$. The integrals
are nonnegative Lebesgue integrals and need not be finite.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.16, p. 157, https://bass.math.uconn.edu/. The hint on p. 442
regularizes the first factor to use Jensen's inequality for the reciprocal. -/
theorem one_le_mul_lintegral_of_one_le_mul [IsProbabilityMeasure μ] {f g : X → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ᵐ x ∂μ, 1 ≤ f x * g x) :
    1 ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  apply le_trans (b := (μ univ) ^ 2) (by simp)
  apply measure_univ_sq_le_mul_lintegral hf.coe_nnreal_ennreal.aemeasurable
    hg.coe_nnreal_ennreal.aemeasurable
  exact hfg.mono fun x hx ↦ by exact_mod_cast hx

/-- **Equality in the integral product bound forces reciprocal constants.**
Let $f$ and $g$ be integrable real functions under a probability measure, with $f\ge0$ and
$fg\ge1$ almost everywhere. Then $(\int f\,d\mu)(\int g\,d\mu)=1$ exactly when, for some
$c>0$, $f=c$ and $g=1/c$ almost everywhere.

Source: derived here. The inequality, not its equality case, is posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.16,
p. 157, https://bass.math.uconn.edu/. -/
theorem integral_mul_integral_eq_one_iff [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hn : 0 ≤ᵐ[μ] f)
    (hfg : ∀ᵐ x ∂μ, 1 ≤ f x * g x) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) = 1 ↔
      ∃ c : ℝ, 0 < c ∧ (f =ᵐ[μ] fun _ ↦ c) ∧ (g =ᵐ[μ] fun _ ↦ c⁻¹) := by
  constructor
  · let a := ∫ x, f x ∂μ
    let b := ∫ x, g x ∂μ
    intro (hab : a * b = 1)
    have ha : 0 < a := lt_of_le_of_ne (integral_nonneg_of_ae hn) fun he ↦ by simp [← he] at hab
    have hb : b ≠ 0 := fun he ↦ by simp [he] at hab
    have hrec : b = a⁻¹ := by
      apply mul_left_cancel₀ ha.ne'
      rwa [mul_inv_cancel₀ ha.ne']
    let D (x : X) := b ^ 2 * f x - 2 * b + g x
    have hD : Integrable D μ := ((hf.const_mul _).sub (integrable_const _)).add hg
    have hsq (x : X) (hx : 1 ≤ f x * g x) : (b * f x - 1) ^ 2 ≤ f x * D x := by
      dsimp [D]
      nlinarith only [hx]
    have hnn : 0 ≤ᵐ[μ] D := by
      filter_upwards [hn, hfg] with x hfx hx
      have hxp : 0 < f x := lt_of_le_of_ne hfx fun he ↦ by norm_num [← he] at hx
      exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hsq x hx)) hxp
    have hzero : (∫ x, D x ∂μ) = 0 := by
      have hs : Integrable (fun x ↦ b ^ 2 * f x - 2 * b) μ :=
        (hf.const_mul (b ^ 2)).sub (integrable_const (2 * b))
      dsimp only [D]
      rw [integral_add hs hg, integral_sub (hf.const_mul (b ^ 2)) (integrable_const (2 * b)),
        integral_const_mul, integral_const]
      change b ^ 2 * a - μ.real univ • (2 * b) + b = 0
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      linear_combination b * hab
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hD).mp hzero
    have hp : ∀ᵐ x ∂μ, f x = a ∧ g x = b := by
      filter_upwards [hz, hfg] with x hx hprod
      have hd : b ^ 2 * f x - 2 * b + g x = 0 := hx
      have hs := hsq x hprod
      change D x = 0 at hx
      rw [hx, mul_zero] at hs
      have hbf : b * f x = 1 := by nlinarith
      have hfa : f x = a := mul_left_cancel₀ hb (hbf.trans (mul_comm b a ▸ hab.symm))
      exact ⟨hfa, by linear_combination hd - b * hbf⟩
    exact ⟨a, ha, hp.mono (fun _ hx ↦ hx.1), hp.mono (fun _ hx ↦ hx.2.trans hrec)⟩
  · rintro ⟨c, hc, hfc, hgc⟩
    rw [integral_congr_ae hfc, integral_congr_ae hgc]
    simp [hc.ne']

end MeasureTheory
