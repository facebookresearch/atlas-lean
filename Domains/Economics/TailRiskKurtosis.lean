/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Laplace
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Moments.Basic

/-!
# Tail risk and kurtosis

Let aggregate output `y` follow, with probability `p ∈ (0, 1]`, the Laplace (symmetric
exponential) law with mean `0` and variance `σ²`, and with probability `1 - p` the uniform law
with mean `0` and variance `σ²`. Its excess kurtosis `E[y⁴] / E[y²]² - 3` is the mixture
`(1 - p) (-6/5) + p · 3` of the excess kurtoses of the two laws, which is negative for every
`p < 2/7`. Yet for every `p > 0` the tail ratio `log Pr(y < -τσ) / log Φ(-τ)` of `y` tends to `0`:
`y` exhibits tail risks relative to the normal distribution. Kurtosis therefore does not measure
tail risk.

The moments come from the Gamma integral (Laplace law) and the power integrals (uniform law).
For the tail, the Laplace component alone gives `Pr(y < -τσ) ≥ (p / 2) e^{-√2 τ}`, while the
Chernoff bound gives `Φ(-τ) ≤ e^{-τ² / 2}`, so the ratio is at most a multiple of `1 / τ`.

## Main results

* `Domains.Economics.TailRiskKurtosis.laplace_uniform_mixture_kurtosis_tail_risk`: the moments
  and excess kurtoses of the two laws and of the mixture, and the limit of the tail ratio.

## References

* D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, *Microeconomic origins of macroeconomic tail
  risks*, American Economic Review 107(1) (2017), 54–108, Section II.A (equation (4),
  Definitions 1 and 2, Example 1 with equation (5) and footnote 13).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Domains.Economics.TailRiskKurtosis

section Laplace

variable {b : ℝ}

/-- Integrals against the centred Laplace law are integrals against its density. -/
private theorem integral_laplaceMeasure (hb : 0 < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂laplaceMeasure 0 b = ∫ x, laplacePDFReal 0 b x * f x := by
  rw [laplaceMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_laplacePDFReal 0 b).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (laplacePDFReal_nonneg hb 0 x)]

/-- The even moments of the centred Laplace density: `∫ x^{2k} e^{-|x|/b} / (2b) = b^{2k} (2k)!`. -/
private theorem laplace_moment_even (hb : 0 < b) (k : ℕ) :
    ∫ x, laplacePDFReal 0 b x * x ^ (2 * k) = b ^ (2 * k) * ((2 * k).factorial : ℝ) := by
  have h1 : ∀ x : ℝ, laplacePDFReal 0 b x * x ^ (2 * k) =
      (fun t : ℝ => (2 * b)⁻¹ * (t ^ (2 * k) * Real.exp (-(b⁻¹ * t)))) |x| := by
    intro x
    simp only [laplacePDFReal, sub_zero, ← (even_two_mul k).pow_abs x]
    rw [show -|x| / b = -(b⁻¹ * |x|) by ring]
    ring
  simp_rw [h1]
  rw [integral_comp_abs (f := fun t : ℝ => (2 * b)⁻¹ * (t ^ (2 * k) * Real.exp (-(b⁻¹ * t)))),
    integral_const_mul]
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((2 * k : ℕ) : ℝ) + 1) (r := b⁻¹)
    (by positivity) (inv_pos.2 hb)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one] at h2
  simp only [Real.rpow_natCast, one_div, inv_inv] at h2
  rw [h2]
  field_simp
  ring

/-- The centred Laplace density has mean zero. -/
private theorem laplace_mean : ∫ x, laplacePDFReal 0 b x * x = 0 := by
  have hodd : ∀ x : ℝ, laplacePDFReal 0 b (-x) * -x = -(laplacePDFReal 0 b x * x) := by
    intro x
    simp only [laplacePDFReal, sub_zero, abs_neg]
    ring
  have h := integral_neg_eq_self (fun x : ℝ => laplacePDFReal 0 b x * x) volume
  simp only [hodd, integral_neg] at h
  linarith

/-- The left tail of the centred Laplace law: `Pr(x < c) = e^{c/b} / 2` for `c ≤ 0`. -/
private theorem laplace_real_Iio (hb : 0 < b) {c : ℝ} (hc : c ≤ 0) :
    (laplaceMeasure 0 b).real (Iio c) = Real.exp (b⁻¹ * c) / 2 := by
  have hint : Integrable (laplacePDFReal 0 b) :=
    Integrable.of_integral_ne_zero (by rw [integral_laplacePDFReal hb]; exact one_ne_zero)
  rw [Measure.real, laplaceMeasure, withDensity_apply _ measurableSet_Iio,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall (laplacePDFReal_nonneg hb 0)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iio fun x _ =>
      laplacePDFReal_nonneg hb 0 x),
    ← integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iic
      (g := fun x => (2 * b)⁻¹ * Real.exp (b⁻¹ * x)) (fun x hx => ?_),
    integral_const_mul, integral_exp_mul_Iic (inv_pos.2 hb)]
  · field_simp
  · simp only [laplacePDFReal, sub_zero]
    rw [abs_of_nonpos ((mem_Iic.1 hx).trans hc), show -(-x) / b = b⁻¹ * x by ring]
    ring

end Laplace

section Uniform

variable {a : ℝ}

/-- Integrals against the uniform law on `[-a, a]`. -/
private theorem integral_uniform (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, f x ∂volume[|Icc (-a) a] = (2 * a)⁻¹ * ∫ x in (-a)..a, f x := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring_nf

private theorem isProbabilityMeasure_uniform (ha : 0 < a) :
    IsProbabilityMeasure (volume[|Icc (-a) a]) :=
  cond_isProbabilityMeasure_of_finite (by rw [Real.volume_Icc]; simp; linarith)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

end Uniform

/-- On a finite measure, a square-integrable real function is integrable. -/
private theorem integrable_id_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (fun x => x ^ 2) ν) : Integrable (fun x : ℝ => x) ν :=
  ((integrable_const 1).add h).mono' continuous_id.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - 1)])

section Mixture

variable {L U : Measure ℝ} {p : ℝ}

private theorem integrable_mixture {f : ℝ → ℝ} (hL : Integrable f L) (hU : Integrable f U) :
    Integrable f (ENNReal.ofReal p • L + ENNReal.ofReal (1 - p) • U) :=
  (hL.smul_measure ENNReal.ofReal_ne_top).add_measure (hU.smul_measure ENNReal.ofReal_ne_top)

private theorem integral_mixture (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℝ → ℝ} (hL : Integrable f L)
    (hU : Integrable f U) :
    ∫ x, f x ∂(ENNReal.ofReal p • L + ENNReal.ofReal (1 - p) • U) =
      p * ∫ x, f x ∂L + (1 - p) * ∫ x, f x ∂U := by
  rw [integral_add_measure (hL.smul_measure ENNReal.ofReal_ne_top)
      (hU.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

end Mixture

section Gaussian

/-- The Chernoff bound for the standard normal law: `Φ(-τ) ≤ e^{-τ²/2}` for `τ ≥ 0`. -/
private theorem gaussian_cdf_neg_le {τ : ℝ} (hτ : 0 ≤ τ) :
    cdf (gaussianReal 0 1) (-τ) ≤ Real.exp (-(τ ^ 2 / 2)) := by
  have h := measure_le_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) (t := -τ) (-τ)
    (by linarith) (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-τ))
  rw [mgf_id_gaussianReal] at h
  rw [cdf_eq_real]
  refine (show (gaussianReal 0 1).real (Iic (-τ)) = (gaussianReal 0 1).real {ω | id ω ≤ -τ}
    from rfl) ▸ h.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The standard normal distribution function is positive. -/
private theorem gaussian_cdf_pos (x : ℝ) : 0 < cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ =>
      gaussianPDFReal_nonneg _ _ _),
    setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => gaussianPDFReal_nonneg _ _ _)
      (integrable_gaussianPDFReal 0 1).integrableOn]
  have hsupp : Function.support (gaussianPDFReal 0 1) = univ :=
    Function.support_eq_univ fun t => (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  rw [hsupp, univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

end Gaussian

/-- **Tail risk and kurtosis.** Let $\sigma > 0$ and $p \in (0, 1]$. Let $L$ be the Laplace
(symmetric exponential) law with location $0$ and scale $\sigma/\sqrt2$, that is, with density
$x \mapsto e^{-\sqrt2\,|x|/\sigma}/(\sqrt2\,\sigma)$, and let $U$ be the uniform law on
$[-\sqrt3\,\sigma, \sqrt3\,\sigma]$. Let $y$ be a real random variable whose law is the mixture
$pL + (1 - p)U$: with probability $p$ it follows $L$, and with probability $1 - p$ it follows $U$.
For a random variable or law $z$, write $\kappa_z = E[z^4]/E[z^2]^2 - 3$ for its excess kurtosis,
and let $\Phi$ be the distribution function of the standard normal law. Then:

1. $L$ and $U$ both have mean $0$ and second moment $\sigma^2$;
2. $\kappa_U = -6/5$, $\kappa_L = 3$ and $\kappa_y = (1 - p)\kappa_U + p\,\kappa_L$, and
   $\kappa_y < 0$ exactly when $p < 2/7$;
3. $y$ is square integrable, with mean $0$ and standard deviation $\sigma$, and
   $\Pr(y < -\tau\sigma) > 0$ for every $\tau > 0$;
4. $y$ exhibits tail risks: $\log\Pr(y < -\tau\sigma)/\log\Phi(-\tau) \to 0$ as $\tau \to \infty$.

Source: Example 1 of D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, *Microeconomic origins of
macroeconomic tail risks*, American Economic Review 107(1) (2017), 54–108, Section II.A,
equation (5) and footnote 13 (the version read: the published version, deposited on the MIT
Department of Economics website), which is stated there for every $p > 0$ and aggregate output
with this mixture law of the symmetric exponential and uniform laws with mean $0$ and variance
$\sigma^2$; the threshold $2/7$ is derived here. -/
public theorem laplace_uniform_mixture_kurtosis_tail_risk {σ p : ℝ} (hσ : 0 < σ)
    (hp : p ∈ Ioc 0 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ}
    (hy : HasLaw y (ENNReal.ofReal p • laplaceMeasure 0 (σ / √2) +
      ENNReal.ofReal (1 - p) • volume[|Icc (-(√3 * σ)) (√3 * σ)]) μ) :
    (∫ x, x ∂laplaceMeasure 0 (σ / √2) = 0 ∧ ∫ x, x ^ 2 ∂laplaceMeasure 0 (σ / √2) = σ ^ 2 ∧
      ∫ x, x ∂volume[|Icc (-(√3 * σ)) (√3 * σ)] = 0 ∧
      ∫ x, x ^ 2 ∂volume[|Icc (-(√3 * σ)) (√3 * σ)] = σ ^ 2) ∧
    ((∫ x, x ^ 4 ∂volume[|Icc (-(√3 * σ)) (√3 * σ)]) /
        (∫ x, x ^ 2 ∂volume[|Icc (-(√3 * σ)) (√3 * σ)]) ^ 2 - 3 = -6 / 5 ∧
      (∫ x, x ^ 4 ∂laplaceMeasure 0 (σ / √2)) /
        (∫ x, x ^ 2 ∂laplaceMeasure 0 (σ / √2)) ^ 2 - 3 = 3 ∧
      (∫ ω, y ω ^ 4 ∂μ) / (∫ ω, y ω ^ 2 ∂μ) ^ 2 - 3 = (1 - p) * (-6 / 5) + p * 3 ∧
      ((∫ ω, y ω ^ 4 ∂μ) / (∫ ω, y ω ^ 2 ∂μ) ^ 2 - 3 < 0 ↔ p < 2 / 7)) ∧
    (MemLp y 2 μ ∧ ∫ ω, y ω ∂μ = 0 ∧ √(variance y μ) = σ ∧
      (∀ τ > 0, 0 < μ.real {ω | y ω < -(τ * σ)}) ∧
      Tendsto (fun τ => Real.log (μ.real {ω | y ω < -(τ * σ)}) /
        Real.log (cdf (gaussianReal 0 1) (-τ))) atTop (𝓝 0)) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hb : 0 < σ / √2 := div_pos hσ (Real.sqrt_pos.2 two_pos)
  have ha : 0 < √3 * σ := mul_pos (Real.sqrt_pos.2 three_pos) hσ
  set L := laplaceMeasure 0 (σ / √2) with hLdef
  set U := volume[|Icc (-(√3 * σ)) (√3 * σ)] with hUdef
  have : IsProbabilityMeasure L := isProbabilityMeasure_laplaceMeasure hb 0
  have : IsProbabilityMeasure U := isProbabilityMeasure_uniform ha
  have hb2 : (σ / √2) ^ 2 = σ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have ha2 : (√3 * σ) ^ 2 = 3 * σ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  -- The moments of the two components.
  have hL1 : ∫ x, x ∂L = 0 := by rw [integral_laplaceMeasure hb]; exact laplace_mean
  have hL2 : ∫ x, x ^ 2 ∂L = σ ^ 2 := by
    have h := laplace_moment_even hb 1
    norm_num at h
    rw [integral_laplaceMeasure hb, h, hb2]
    ring
  have hL4 : ∫ x, x ^ 4 ∂L = 6 * σ ^ 4 := by
    have h := laplace_moment_even hb 2
    norm_num [Nat.factorial] at h
    rw [integral_laplaceMeasure hb, h, show (σ / √2) ^ 4 = ((σ / √2) ^ 2) ^ 2 by ring, hb2]
    ring
  have hU1 : ∫ x, x ∂U = 0 := by rw [integral_uniform ha, integral_id]; ring
  have hU2 : ∫ x, x ^ 2 ∂U = σ ^ 2 := by
    rw [integral_uniform ha, integral_pow, show σ ^ 2 = (√3 * σ) ^ 2 / 3 by rw [ha2]; ring]
    field_simp
    ring
  have hU4 : ∫ x, x ^ 4 ∂U = 9 / 5 * σ ^ 4 := by
    rw [integral_uniform ha, integral_pow,
      show 9 / 5 * σ ^ 4 = ((√3 * σ) ^ 2) ^ 2 / 5 by rw [ha2]; ring]
    field_simp
    ring
  have iL2 : Integrable (fun x => x ^ 2) L :=
    Integrable.of_integral_ne_zero (by rw [hL2]; positivity)
  have iL4 : Integrable (fun x => x ^ 4) L :=
    Integrable.of_integral_ne_zero (by rw [hL4]; positivity)
  have iU2 : Integrable (fun x => x ^ 2) U :=
    Integrable.of_integral_ne_zero (by rw [hU2]; positivity)
  have iU4 : Integrable (fun x => x ^ 4) U :=
    Integrable.of_integral_ne_zero (by rw [hU4]; positivity)
  -- The moments of the mixture and of `y`.
  set ν := ENNReal.ofReal p • L + ENNReal.ofReal (1 - p) • U with hν
  have hν1 : ∫ x, x ∂ν = 0 := by
    rw [integral_mixture hp0.le hp1 (integrable_id_of_sq iL2) (integrable_id_of_sq iU2), hL1, hU1]
    ring
  have hν2 : ∫ x, x ^ 2 ∂ν = σ ^ 2 := by
    rw [integral_mixture hp0.le hp1 iL2 iU2, hL2, hU2]
    ring
  have hν4 : ∫ x, x ^ 4 ∂ν = p * (6 * σ ^ 4) + (1 - p) * (9 / 5 * σ ^ 4) := by
    rw [integral_mixture hp0.le hp1 iL4 iU4, hL4, hU4]
  have hy2 : ∫ ω, y ω ^ 2 ∂μ = σ ^ 2 := by
    have h := hy.integral_comp (f := fun x : ℝ => x ^ 2) (continuous_pow 2).aestronglyMeasurable
    simp only [Function.comp_def] at h
    rw [h, hν2]
  have hy4 : ∫ ω, y ω ^ 4 ∂μ = p * (6 * σ ^ 4) + (1 - p) * (9 / 5 * σ ^ 4) := by
    have h := hy.integral_comp (f := fun x : ℝ => x ^ 4) (continuous_pow 4).aestronglyMeasurable
    simp only [Function.comp_def] at h
    rw [h, hν4]
  have hκ : (∫ ω, y ω ^ 4 ∂μ) / (∫ ω, y ω ^ 2 ∂μ) ^ 2 - 3 = (1 - p) * (-6 / 5) + p * 3 := by
    rw [hy4, hy2]
    field_simp
    ring
  -- The tail of `y`.
  have : IsProbabilityMeasure ν := ⟨by
    simp only [hν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0.le (by linarith)]
    simp⟩
  have : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  have htail : ∀ τ, 0 ≤ τ → p / 2 * Real.exp (-(√2 * τ)) ≤ μ.real {ω | y ω < -(τ * σ)} := by
    intro τ hτ
    rw [hy.measureReal_eq (p := fun x => x < -(τ * σ)) measurableSet_Iio]
    have hle : ENNReal.ofReal p * L (Iio (-(τ * σ))) ≤ ν (Iio (-(τ * σ))) := by
      simp only [hν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_self_add
    have h2 := ENNReal.toReal_mono (measure_ne_top ν _) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le] at h2
    have hL := laplace_real_Iio hb (c := -(τ * σ)) (by nlinarith)
    rw [show (σ / √2)⁻¹ * -(τ * σ) = -(√2 * τ) by field_simp] at hL
    calc p / 2 * Real.exp (-(√2 * τ)) = p * L.real (Iio (-(τ * σ))) := by rw [hL]; ring
      _ ≤ ν.real {x | x < -(τ * σ)} := h2
  have hΦ : ∀ τ, 0 ≤ τ → Real.log (cdf (gaussianReal 0 1) (-τ)) ≤ -(τ ^ 2 / 2) := fun τ hτ =>
    (Real.log_le_log (gaussian_cdf_pos _) (gaussian_cdf_neg_le hτ)).trans_eq (Real.log_exp _)
  have hlogp : Real.log (p / 2) < 0 := Real.log_neg (by positivity) (by linarith)
  have hg : Tendsto (fun τ : ℝ => (√2 * τ - Real.log (p / 2)) / (τ ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => 2 * √2 * τ⁻¹ - 2 * Real.log (p / 2) * τ⁻¹ ^ 2) atTop
        (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (2 * √2)).sub
        ((tendsto_inv_atTop_zero.pow 2).const_mul (2 * Real.log (p / 2)))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    field_simp
  refine ⟨⟨hL1, hL2, hU1, hU2⟩, ⟨?_, ?_, hκ, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hU4, hU2]
    field_simp
    ring
  · rw [hL4, hL2]
    field_simp
    ring
  · rw [hκ]
    constructor <;> intro h <;> linarith
  · exact hy.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_mixture iL2 iU2))
  · rw [hy.integral_eq, hν1]
  · rw [hy.variance_eq, variance_of_integral_eq_zero aemeasurable_id (by simpa using hν1)]
    simp only [id]
    rw [hν2, Real.sqrt_sq hσ.le]
  · intro τ hτ
    exact lt_of_lt_of_le (by positivity) (htail τ hτ.le)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with τ hτ
      exact div_nonneg_of_nonpos (Real.log_nonpos measureReal_nonneg measureReal_le_one)
        ((hΦ τ hτ.le).trans (by nlinarith))
    · filter_upwards [eventually_gt_atTop 0] with τ hτ
      have hpos : 0 < p / 2 * Real.exp (-(√2 * τ)) := by positivity
      have hlogP : Real.log (p / 2) - √2 * τ ≤ Real.log (μ.real {ω | y ω < -(τ * σ)}) := by
        have h := Real.log_le_log hpos (htail τ hτ.le)
        rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          ← sub_eq_add_neg] at h
      have hden := hΦ τ hτ.le
      rw [← neg_div_neg_eq]
      exact div_le_div₀ (by nlinarith [Real.sqrt_nonneg 2]) (by linarith) (by positivity)
        (by linarith)

end Domains.Economics.TailRiskKurtosis
