/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Basic.Real.Sign
public import MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistribution

/-!
# Fourier transforms of the Cauchy kernels and their boundary values

With the Fourier normalization using $2\pi$, the regularized kernels
$(x \pm i\varepsilon)^{-1}$ are inverse Fourier integrals of exponentially
damped densities on opposite half-lines. The boundary transforms have exact support
on the corresponding closed half-lines, and the jump is a multiple of the Dirac delta.
-/

open Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace MathlibExt.Analysis.Distribution

open Complex

/-- **Damped Fourier integral of $1/(x + i\varepsilon)$.** For real $x$ and $\varepsilon > 0$,
$1/(x + i\varepsilon) = -2\pi i \int_0^\infty e^{-2\pi\varepsilon w}\, e^{2\pi i x w}\, dw$.

Derived here. -/
public theorem inv_add_mul_I_eq_integral_Ioi (x ε : ℝ) (hε : 0 < ε) :
    1 / ((x : ℂ) + ε * I) =
      (-(2 * (Real.pi : ℂ) * I)) *
        (∫ w : ℝ in Ioi 0,
          (Real.exp (-2 * Real.pi * ε * w) : ℂ) *
            Complex.exp (2 * Real.pi * I * x * w)) := by
  let a : ℂ := (2 * (Real.pi : ℂ) * I) * ((x : ℂ) + ε * I)
  have ha : a.re < 0 := by
    dsimp [a]
    simp [Complex.mul_re, Complex.mul_im]
    nlinarith [mul_pos Real.pi_pos hε]
  have hz : ((x : ℂ) + ε * I) ≠ 0 := by
    intro hz
    simp [a, hz] at ha
  have hexp (w : ℝ) :
      Complex.exp (a * w) =
        (Real.exp (-2 * Real.pi * ε * w) : ℂ) *
          Complex.exp (2 * Real.pi * I * x * w) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [a]
    linear_combination (2 * (Real.pi : ℂ) * ε * w) * Complex.I_sq
  simp_rw [← hexp]
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hk : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  dsimp [a]
  field_simp

/-- **Damped Fourier integral of $1/(x - i\varepsilon)$.** For real $x$ and $\varepsilon > 0$,
$1/(x - i\varepsilon) = 2\pi i \int_{-\infty}^0 e^{2\pi\varepsilon w}\, e^{2\pi i x w}\, dw$.

Derived here. -/
public theorem inv_sub_mul_I_eq_integral_Iio (x ε : ℝ) (hε : 0 < ε) :
    1 / ((x : ℂ) - ε * I) =
      (2 * (Real.pi : ℂ) * I) *
        (∫ w : ℝ in Iio 0,
          (Real.exp (2 * Real.pi * ε * w) : ℂ) *
            Complex.exp (2 * Real.pi * I * x * w)) := by
  let a : ℂ := (2 * (Real.pi : ℂ) * I) * ((x : ℂ) - ε * I)
  have ha : 0 < a.re := by
    dsimp [a]
    simp [Complex.mul_re, Complex.mul_im]
    nlinarith [mul_pos Real.pi_pos hε]
  have hz : ((x : ℂ) - ε * I) ≠ 0 := by
    intro hz
    simp [a, hz] at ha
  have hexp (w : ℝ) :
      Complex.exp (a * w) =
        (Real.exp (2 * Real.pi * ε * w) : ℂ) *
          Complex.exp (2 * Real.pi * I * x * w) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [a]
    linear_combination -(2 * (Real.pi : ℂ) * ε * w) * Complex.I_sq
  simp_rw [← hexp]
  rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Iic ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hk : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  dsimp [a]
  field_simp


private theorem fourierInv_setDamping (a x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    𝓕⁻ (s.indicator fun w : ℝ => (Real.exp (a * w) : ℂ)) x =
      ∫ w : ℝ in s, (Real.exp (a * w) : ℂ) * Complex.exp (2 * Real.pi * I * x * w) := by
  rw [Real.fourierInv_eq', ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ s
  · simp only [indicator_of_mem hw, smul_eq_mul, Real.inner_apply]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · simp [hw]

private theorem integral_fourierInv_mul_eq (d : ℝ → ℂ) (hd : Integrable d)
    (φ : SchwartzMap ℝ ℂ) :
    (∫ x, 𝓕⁻ d x * φ x) = ∫ w, d w * 𝓕⁻ φ w := by
  have hflip : (-(innerₗ ℝ)).flip = -(innerₗ ℝ) := by
    ext
    simp
  simp only [SchwartzMap.fourierInv_coe]
  simpa [hflip] using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (.mul ℂ ℂ) (L := -(innerₗ ℝ)) Real.continuous_fourierChar continuous_inner.neg hd φ.integrable

private theorem setDamping_integrable (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (h : IntegrableOn (fun w : ℝ => Complex.exp ((a : ℂ) * w)) s) :
    Integrable (s.indicator fun w : ℝ => (Real.exp (a * w) : ℂ)) := by
  apply IntegrableOn.integrable_indicator _ hs
  simpa [Complex.ofReal_exp, Complex.ofReal_mul] using h

private theorem pairing_eq_setIntegral (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hd : Integrable (s.indicator fun w : ℝ => (Real.exp (a * w) : ℂ)))
    (k : ℝ → ℂ) (c : ℂ) (hk : ∀ x : ℝ, k x = c *
      (∫ w : ℝ in s, (Real.exp (a * w) : ℂ) * Complex.exp (2 * Real.pi * I * x * w)))
    (ψ : SchwartzMap ℝ ℂ) :
    (∫ x, k x * 𝓕 ψ x) = c * ∫ w in s, (Real.exp (a * w) : ℂ) * ψ w := by
  let d : ℝ → ℂ := s.indicator fun w : ℝ => (Real.exp (a * w) : ℂ)
  calc
    _ = c * (∫ x, 𝓕⁻ d x * 𝓕 ψ x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change k x * 𝓕 ψ x = c * (𝓕⁻ d x * 𝓕 ψ x)
      rw [hk x, show 𝓕⁻ d x = _ from fourierInv_setDamping a x hs, mul_assoc]
    _ = c * (∫ w, d w * ψ w) := by
      rw [integral_fourierInv_mul_eq d hd, FourierTransform.fourierInv_fourier_eq]
    _ = _ := by
      rw [← integral_indicator hs]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ s <;> simp [d, hw]

open PlemeljLimitTemperedDistributionWanted

/-- **Fourier transform of $1/(x + i\varepsilon)$.** For $\varepsilon > 0$ and every
complex-valued Schwartz function $\psi$ on $\mathbb R$,
$\int_{\mathbb R} \hat\psi(x)/(x + i\varepsilon)\, dx$ equals
$-2\pi i \int_0^\infty e^{-2\pi\varepsilon w}\, \psi(w)\, dw$, where
$\hat\psi(x) = \int_{\mathbb R} e^{-2\pi i x w}\, \psi(w)\, dw$ is Mathlib's Fourier transform.

Derived here. -/
public theorem uPlusEps_fourier_apply (ε : ℝ) (hε : 0 < ε) (ψ : SchwartzMap ℝ ℂ) :
    uPlusEps ε (𝓕 ψ) = -(2 * (Real.pi : ℂ) * I) *
      ∫ w : ℝ in Ioi 0, (Real.exp (-2 * Real.pi * ε * w) : ℂ) * ψ w := by
  have ha : -2 * Real.pi * ε < 0 := by
    nlinarith [mul_pos Real.pi_pos hε]
  apply pairing_eq_setIntegral _ measurableSet_Ioi
  · exact setDamping_integrable _ measurableSet_Ioi
      (integrableOn_exp_mul_complex_Ioi (by simpa only [ofReal_re] using ha) 0)
  · intro x
    simpa only [one_div] using inv_add_mul_I_eq_integral_Ioi x ε hε

/-- **Fourier transform of $1/(x - i\varepsilon)$.** For $\varepsilon > 0$ and every
complex-valued Schwartz function $\psi$ on $\mathbb R$,
$\int_{\mathbb R} \hat\psi(x)/(x - i\varepsilon)\, dx$ equals
$2\pi i \int_{-\infty}^0 e^{2\pi\varepsilon w}\, \psi(w)\, dw$, where
$\hat\psi(x) = \int_{\mathbb R} e^{-2\pi i x w}\, \psi(w)\, dw$ is Mathlib's Fourier transform.

Derived here. -/
public theorem uMinusEps_fourier_apply (ε : ℝ) (hε : 0 < ε) (ψ : SchwartzMap ℝ ℂ) :
    uMinusEps ε (𝓕 ψ) = (2 * (Real.pi : ℂ) * I) *
      ∫ w : ℝ in Iio 0, (Real.exp (2 * Real.pi * ε * w) : ℂ) * ψ w := by
  have ha : 0 < 2 * Real.pi * ε := by positivity
  apply pairing_eq_setIntegral _ measurableSet_Iio
  · exact setDamping_integrable _ measurableSet_Iio
      ((integrableOn_exp_mul_complex_Iic (by simpa only [ofReal_re] using ha) 0).mono_set
        Iio_subset_Iic_self)
  · intro x
    simpa only [one_div] using inv_sub_mul_I_eq_integral_Iio x ε hε

/-- **The regularized Cauchy kernels as tempered distributions.** For $\varepsilon > 0$ there are
tempered distributions $u_+^\varepsilon$ and $u_-^\varepsilon$ on $\mathbb R$ such that
$\langle u_\pm^\varepsilon, \varphi\rangle = \int_{\mathbb R} \varphi(x)/(x \pm i\varepsilon)\, dx$
for every complex-valued Schwartz function $\varphi$, and, for every Schwartz function $\psi$,
$\langle \widehat{u_+^\varepsilon}, \psi\rangle$ equals
$-2\pi i \int_0^\infty e^{-2\pi\varepsilon w}\, \psi(w)\, dw$ and
$\langle \widehat{u_-^\varepsilon}, \psi\rangle$ equals
$2\pi i \int_{-\infty}^0 e^{2\pi\varepsilon w}\, \psi(w)\, dw$. Here the Fourier transform of a
tempered distribution $u$ is $\langle \hat u, \psi\rangle = \langle u, \hat\psi\rangle$, with
Mathlib's $\hat\psi(x) = \int_{\mathbb R} e^{-2\pi i x w}\, \psi(w)\, dw$.

Derived here. -/
public theorem exists_cauchyKernels_fourier (ε : ℝ) (hε : 0 < ε) :
    ∃ uPlusε uMinusε : TemperedDistribution ℝ ℂ,
      (∀ φ : SchwartzMap ℝ ℂ, uPlusε φ = uPlusEps ε φ) ∧
      (∀ φ : SchwartzMap ℝ ℂ, uMinusε φ = uMinusEps ε φ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uPlusε) ψ = -(2 * (Real.pi : ℂ) * I) *
          (∫ w in Ioi (0 : ℝ), (Real.exp (-2 * Real.pi * ε * w) : ℂ) * ψ w)) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uMinusε) ψ = (2 * (Real.pi : ℂ) * I) *
          (∫ w in Iio (0 : ℝ), (Real.exp (2 * Real.pi * ε * w) : ℂ) * ψ w)) := by
  obtain ⟨u, v, hu, hv⟩ := exists_temperedDistribution_tendsto_inv_add_mul_I.1 ε hε
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · intro ψ
    rw [TemperedDistribution.fourier_apply, hu, uPlusEps_fourier_apply ε hε]
  · intro ψ
    rw [TemperedDistribution.fourier_apply, hv, uMinusEps_fourier_apply ε hε]

private theorem tendsto_setDamping (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (ha : ∀ w ∈ s, a * w ≤ 0) (ψ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ w in s, (Real.exp (a * ε * w) : ℂ) * ψ w)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w in s, ψ w)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖ψ w‖)
  · exact .of_forall fun ε => (show Continuous
      (fun w : ℝ => (Real.exp (a * ε * w) : ℂ) * ψ w) by fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
    filter_upwards [ae_restrict_mem hs] with w hw
    have hexp : a * ε * w ≤ 0 := by
      rw [show a * ε * w = (a * w) * ε by ring]
      exact mul_nonpos_of_nonpos_of_nonneg (ha w hw) (le_of_lt (mem_Ioi.mp hε))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hexp)
  · exact ψ.integrable.norm.integrableOn
  · apply ae_of_all
    intro w
    have hc : Continuous (fun ε : ℝ => (Real.exp (a * ε * w) : ℂ) * ψ w) := by fun_prop
    have ht := hc.continuousAt (x := (0 : ℝ))
    simpa using ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- **Fourier transform of the positive boundary value.** Let $u$ be the tempered
distribution obtained as $\varepsilon\to0^+$ from the kernels $1/(x+i\varepsilon)$, with
convergence tested against every complex Schwartz function on $\mathbb R$.
Then $\langle\hat u,\psi\rangle=-2\pi i\int_0^\infty\psi(w)\,dw$ for every such $\psi$.
For a complex-valued Schwartz function $\psi$ on $\mathbb R$, the Fourier transform
of a tempered distribution acts by $\langle\hat u,\psi\rangle=\langle u,\hat\psi\rangle$,
where $\hat\psi$ uses the kernel $e^{-2\pi i xw}$.

Derived here. -/
public theorem uPlus_fourier_apply {u : TemperedDistribution ℝ ℂ}
    (hu : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uPlusEps ε φ) (𝓝[>] 0) (𝓝 (u φ))) (ψ : SchwartzMap ℝ ℂ) :
    (𝓕 u) ψ = -(2 * (Real.pi : ℂ) * I) * ∫ w in Ioi (0 : ℝ), ψ w := by
  have h := tendsto_setDamping (-2 * Real.pi) measurableSet_Ioi
    (fun w hw => mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (mem_Ioi.mp hw).le) ψ
  rw [TemperedDistribution.fourier_apply]
  refine tendsto_nhds_unique (hu (𝓕 ψ)) ((h.const_mul (-(2 * (Real.pi : ℂ) * I))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  exact (uPlusEps_fourier_apply ε (mem_Ioi.mp hε) ψ).symm

/-- **Fourier transform of the negative boundary value.** Let $u$ be the tempered
distribution obtained as $\varepsilon\to0^+$ from the kernels $1/(x-i\varepsilon)$, with
convergence tested against every complex Schwartz function on $\mathbb R$.
Then $\langle\hat u,\psi\rangle=2\pi i\int_{-\infty}^0\psi(w)\,dw$ for every such $\psi$.
For a complex-valued Schwartz function $\psi$ on $\mathbb R$, the Fourier transform
of a tempered distribution acts by $\langle\hat u,\psi\rangle=\langle u,\hat\psi\rangle$,
where $\hat\psi$ uses the kernel $e^{-2\pi i xw}$.

Derived here. -/
public theorem uMinus_fourier_apply {u : TemperedDistribution ℝ ℂ}
    (hu : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uMinusEps ε φ) (𝓝[>] 0) (𝓝 (u φ))) (ψ : SchwartzMap ℝ ℂ) :
    (𝓕 u) ψ = (2 * (Real.pi : ℂ) * I) * ∫ w in Iio (0 : ℝ), ψ w := by
  have h := tendsto_setDamping (2 * Real.pi) measurableSet_Iio
    (fun w hw => mul_nonpos_of_nonneg_of_nonpos (by positivity) (mem_Iio.mp hw).le) ψ
  rw [TemperedDistribution.fourier_apply]
  refine tendsto_nhds_unique (hu (𝓕 ψ)) ((h.const_mul (2 * (Real.pi : ℂ) * I)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  exact (uMinusEps_fourier_apply ε (mem_Ioi.mp hε) ψ).symm

/-- **Jump of the Cauchy boundary values.** Let $u$ and $v$ be the tempered-distribution
limits of $1/(x+i\varepsilon)$ and $1/(x-i\varepsilon)$, respectively, as $\varepsilon\to0^+$
against every complex Schwartz function on $\mathbb R$. Then $u-v=-2\pi i\,\delta_0$,
with $\delta_0$ the Dirac distribution at zero.

Derived here. -/
public theorem cauchyBoundary_sub_eq_delta {u v : TemperedDistribution ℝ ℂ}
    (hu : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uPlusEps ε φ) (𝓝[>] 0) (𝓝 (u φ)))
    (hv : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uMinusEps ε φ) (𝓝[>] 0) (𝓝 (v φ))) :
    u - v = (-(2 * (Real.pi : ℂ) * I)) • TemperedDistribution.delta (0 : ℝ) := by
  have heq : 𝓕 (u - v) = 𝓕 ((-(2 * (Real.pi : ℂ) * I)) •
      TemperedDistribution.delta (0 : ℝ)) := by
    rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul,
      TemperedDistribution.fourier_delta_zero]
    ext ψ
    change (𝓕 u) ψ - (𝓕 v) ψ = -(2 * (Real.pi : ℂ) * I) *
      (volume : Measure ℝ).toTemperedDistribution ψ
    rw [uPlus_fourier_apply hu, uMinus_fourier_apply hv,
      Measure.toTemperedDistribution_apply (volume : Measure ℝ) ψ]
    have hψ : Integrable (ψ : ℝ → ℂ) (volume : Measure ℝ) := ψ.integrable
    have hs := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hψ.integrableOn hψ.integrableOn
    rw [integral_Iic_eq_integral_Iio] at hs
    rw [← hs]
    ring
  have h := congrArg (fun z : TemperedDistribution ℝ ℂ => 𝓕⁻ z) heq
  simpa only [FourierTransform.fourierInv_fourier_eq] using h

private theorem integral_sign_mul (ψ : SchwartzMap ℝ ℂ) :
    (∫ w : ℝ, (Real.sign w : ℂ) * ψ w) =
      (∫ w in Ioi (0 : ℝ), ψ w) - (∫ w in Iio (0 : ℝ), ψ w) := by
  calc
    _ = ∫ w : ℝ, (Ioi (0 : ℝ)).indicator (⇑ψ) w - (Iio (0 : ℝ)).indicator (⇑ψ) w := by
      apply integral_congr_ae (ae_of_all _ fun w => ?_)
      rcases lt_trichotomy w 0 with h | rfl | h
      · simp [Real.sign_of_neg h, h, not_lt_of_ge h.le]
      · simp
      · simp [Real.sign_of_pos h, h, not_lt_of_ge h.le]
    _ = _ := by
      rw [integral_sub (ψ.integrable.indicator measurableSet_Ioi)
        (ψ.integrable.indicator measurableSet_Iio), integral_indicator measurableSet_Ioi,
        integral_indicator measurableSet_Iio]

/-- **Fourier transform of the mean of the Cauchy boundary values.** Let $u$ and $v$
be the tempered-distribution limits of $1/(x+i\varepsilon)$ and $1/(x-i\varepsilon)$,
respectively, as $\varepsilon\to0^+$ against every complex Schwartz function on $\mathbb R$.
Then $\langle\widehat{(u+v)/2},\psi\rangle
=-i\pi\int_{\mathbb R}\operatorname{sgn}(w)\,\psi(w)\,dw$ for every such $\psi$.
For a complex-valued Schwartz function $\psi$ on $\mathbb R$, the Fourier transform
of a tempered distribution acts by $\langle\hat u,\psi\rangle=\langle u,\hat\psi\rangle$,
where $\hat\psi$ uses the kernel $e^{-2\pi i xw}$.

Derived here. -/
public theorem cauchyBoundary_mean_fourier_apply {u v : TemperedDistribution ℝ ℂ}
    (hu : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uPlusEps ε φ) (𝓝[>] 0) (𝓝 (u φ)))
    (hv : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uMinusEps ε φ) (𝓝[>] 0) (𝓝 (v φ))) (ψ : SchwartzMap ℝ ℂ) :
    (𝓕 ((1 / 2 : ℂ) • (u + v))) ψ =
      -((Real.pi : ℂ) * I) * ∫ w : ℝ, (Real.sign w : ℂ) * ψ w := by
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_add]
  change (1 / 2 : ℂ) * ((𝓕 u) ψ + (𝓕 v) ψ) = _
  rw [uPlus_fourier_apply hu, uMinus_fourier_apply hv, integral_sign_mul]
  ring


private theorem dsupport_const_mul_setIntegral {s : Set ℝ} (hs : IsOpen s)
    {c : ℂ} (hc : c ≠ 0) :
    Distribution.dsupport (fun ψ : SchwartzMap ℝ ℂ => c * ∫ w in s, ψ w) = closure s := by
  apply subset_antisymm
  · intro x hx
    rw [Distribution.mem_dsupport_iff] at hx
    apply hx (closure s) _ isClosed_closure
    intro ψ hψ
    have hzero : (∫ w in s, ψ w) = 0 := by
      have hz : (∫ _w in s, (0 : ℂ)) = 0 := by simp
      rw [← hz]
      exact setIntegral_congr_fun hs.measurableSet fun w hw =>
        image_eq_zero_of_notMem_tsupport fun hmem => (hψ hmem) (subset_closure hw)
    simp [hzero]
  · apply closure_minimal _ Distribution.isClosed_dsupport
    intro x hx
    rw [Distribution.mem_dsupport_iff_forall_exists_ne]
    intro o hxo ho
    have hn : o ∩ s ∈ 𝓝 x := (ho.inter hs).mem_nhds ⟨hxo, hx⟩
    obtain ⟨b, hb, hbcompact, hbsmooth, hbnonneg, hbx⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) hn
    have hbcompactC : HasCompactSupport (Complex.ofRealCLM ∘ b) := hbcompact.comp_left rfl
    let ψ := hbcompactC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hbsmooth)
    have hψ : tsupport ψ ⊆ o ∩ s := by
      change tsupport (Complex.ofRealCLM ∘ b) ⊆ o ∩ s
      exact (tsupport_comp_subset (show Complex.ofRealCLM 0 = 0 by simp) b).trans hb
    have hset : (∫ w in s, ψ w) = ∫ w : ℝ, ψ w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw =>
        image_eq_zero_of_notMem_tsupport fun hmem => hw (hψ hmem).2
    have hpos : 0 < ∫ w : ℝ, b w :=
      integral_pos_of_integrable_nonneg_ne_zero hbsmooth.continuous
        (hbsmooth.continuous.integrable_of_hasCompactSupport hbcompact)
        (fun w => (hbnonneg (mem_range_self w)).1) (by rw [hbx]; exact one_ne_zero)
    refine ⟨ψ, hψ.trans inter_subset_left, mul_ne_zero hc ?_⟩
    rw [hset]
    change (∫ w : ℝ, (b w : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact_mod_cast hpos.ne'

/-- **Support of the Fourier transform of $1/(x + i0)$.** Let $u$ be a tempered distribution on
$\mathbb R$ such that, for every complex-valued Schwartz function $\varphi$,
$\langle u, \varphi\rangle$ is the limit as $\varepsilon \to 0^+$ of
$\int_{\mathbb R} \varphi(x)/(x + i\varepsilon)\, dx$.
Then the support of its Fourier transform $\hat u$, given by
$\langle \hat u, \psi\rangle = \langle u, \hat\psi\rangle$, is exactly $[0, \infty)$.

Derived here. -/
public theorem uPlus_fourier_dsupport {u : TemperedDistribution ℝ ℂ}
    (hu : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uPlusEps ε φ) (𝓝[>] 0) (𝓝 (u φ))) :
    Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 u) φ) = Ici (0 : ℝ) := by
  simp_rw [uPlus_fourier_apply hu]
  rw [dsupport_const_mul_setIntegral isOpen_Ioi, closure_Ioi]
  simp [Real.pi_ne_zero]

/-- **Support of the Fourier transform of $1/(x - i0)$.** Let $u$ be a tempered distribution on
$\mathbb R$ such that, for every complex-valued Schwartz function $\varphi$,
$\langle u, \varphi\rangle$ is the limit as $\varepsilon \to 0^+$ of
$\int_{\mathbb R} \varphi(x)/(x - i\varepsilon)\, dx$.
Then the support of its Fourier transform $\hat u$, given by
$\langle \hat u, \psi\rangle = \langle u, \hat\psi\rangle$, is exactly $(-\infty, 0]$.

Derived here. -/
public theorem uMinus_fourier_dsupport {u : TemperedDistribution ℝ ℂ}
    (hu : ∀ φ : SchwartzMap ℝ ℂ,
      Tendsto (fun ε : ℝ => uMinusEps ε φ) (𝓝[>] 0) (𝓝 (u φ))) :
    Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 u) φ) = Iic (0 : ℝ) := by
  simp_rw [uMinus_fourier_apply hu]
  rw [dsupport_const_mul_setIntegral isOpen_Iio, closure_Iio]
  simp [Real.pi_ne_zero]
end MathlibExt.Analysis.Distribution
