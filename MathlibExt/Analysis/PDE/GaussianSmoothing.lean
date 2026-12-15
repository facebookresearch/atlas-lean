/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Analysis.PDE.HeatKernel
public import Mathlib.Analysis.InnerProductSpace.Laplacian

open MeasureTheory Complex Real ProbabilityTheory Laplacian
open scoped RealInnerProductSpace

/-!
# Gaussian smoothing on a finite-dimensional inner product space

On a finite-dimensional real inner product space `V`, `heat s f x = 𝔼 f (x + √s W)`, where `W` is a
standard Gaussian vector (`ProbabilityTheory.stdGaussian V`, identity covariance). So for `s ≥ 0`,
`heat s` averages against the centred Gaussian of covariance `s · I`, and `heat 0` is the identity.

**Covariance convention.** The heat kernel `MathlibExt.Analysis.PDE.HeatKernel.heatKernel V t`
(generator `Δ`) has covariance `2t · I`, so `heat (2 * t) f x = ∫ heatKernel V t z * f (x - z) dz`
for `t > 0` (`integral_heatKernel_mul_sub`).

## Main results

* `heat_heat`: the semigroup law `heat s (heat s' f) = heat (s + s') f` for `s, s' ≥ 0` and bounded
  continuous `f`. It rests on the measure identity `a W + b W' ∼ √(a² + b²) W` for independent
  standard Gaussian vectors, proved with characteristic functions.
* `integral_heat_affine`: `𝔼 heat s f (p + l W) = heat (l² + s) f p` for `s ≥ 0`.
* `laplacian_eq_sum_fderiv`: Mathlib's Laplacian `Δ` of a `C²` function as the sum of iterated
  directional derivatives along an orthonormal basis.
* For `BddSmooth f` (smooth, with every iterated derivative bounded), uniformly in `x` and `s ≥ 0`:
  `BddSmooth.abs_heat_sub_le`, `BddSmooth.abs_heat_sub_sub_le` and
  `BddSmooth.abs_heat_sub_sub_sub_le` bound the Taylor remainders of `heat s f x` in `s` by
  `K/2 · s`, `K/4 · s²` and `K/8 · s³`, where `K` bounds `Δ f`, `Δ (Δ f)` or `Δ (Δ (Δ f))`.
  `BddSmooth.abs_heat_sub_heat_variance_le` and `BddSmooth.abs_heat_sub_heat_sub_le` compare two
  variances, and `BddSmooth.hasDerivAt_heat_mehler` differentiates along
  `θ ↦ heat (δ (1 - θ²)) f (y + θ v)`. The heat equation `∂ₛ heat s f = ½ heat s (Δ f)` for
  `s > 0` comes from Gaussian integration by parts.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.GaussianSmoothing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The centred isotropic Gaussian density of variance `s` in each direction. -/
private noncomputable def gaussKernel (s : ℝ) (z : V) : ℝ :=
  (2 * π * s) ^ (-(Module.finrank ℝ V : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * s))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma gaussKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (z : V) : 0 ≤ gaussKernel s z := by
  unfold gaussKernel
  positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma continuous_gaussKernel (s : ℝ) : Continuous (gaussKernel s : V → ℝ) := by
  unfold gaussKernel; fun_prop

/-- The complex Gaussian integral `∫ exp(-‖z‖²/(2s) + I ⟪z, t⟫) = (2πs)^{n/2} exp(-s‖t‖²/2)`. -/
private lemma integral_gauss_char {s : ℝ} (hs : 0 < s) (t : V) :
    ∫ z : V, Complex.exp (-(1 / (2 * s) : ℝ) * ‖z‖ ^ 2 + I * ⟪t, z⟫) =
      ((2 * π * s) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) *
        Complex.exp (-(s * ‖t‖ ^ 2 / 2 : ℝ)) := by
  have hb : 0 < (((1 / (2 * s) : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb I t
  convert this using 2
  · rw [show (π : ℂ) / ((1 / (2 * s) : ℝ) : ℂ) = ((2 * π * s : ℝ) : ℂ) by push_cast; field_simp]
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  · congr 1
    rw [Complex.I_sq]
    push_cast
    field_simp
    ring

private lemma integrable_gaussKernel {s : ℝ} (hs : 0 < s) : Integrable (gaussKernel s : V → ℝ) := by
  have hb : 0 < (((1 / (2 * s) : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
  have h' : Integrable (fun z : V => Real.exp (-(1 / (2 * s)) * ‖z‖ ^ 2)) := by
    refine (h.norm).congr ?_
    filter_upwards with z
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    norm_cast
  refine (h'.const_mul ((2 * π * s) ^ (-(Module.finrank ℝ V : ℝ) / 2))).congr ?_
  filter_upwards with z
  unfold gaussKernel
  congr 2
  field_simp

/-- The Gaussian measure of variance `s`, as a density measure. -/
private noncomputable def gaussMeasure (s : ℝ) : Measure V :=
  volume.withDensity fun z => ENNReal.ofReal (gaussKernel s z)

private instance isFiniteMeasure_gaussMeasure {s : ℝ} [Fact (0 < s)] :
    IsFiniteMeasure (gaussMeasure s : Measure V) :=
  isFiniteMeasure_withDensity_ofReal (integrable_gaussKernel (Fact.out)).2

private lemma charFun_gaussMeasure {s : ℝ} (hs : 0 < s) (t : V) :
    charFun (gaussMeasure s : Measure V) t = Complex.exp (-(s * ‖t‖ ^ 2 / 2 : ℝ)) := by
  rw [charFun_apply, gaussMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_gaussKernel s).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussKernel_nonneg hs.le _)]
  have h := integral_gauss_char hs t
  have e : ∀ z : V, gaussKernel s z • Complex.exp (⟪z, t⟫ * I) =
      ((2 * π * s) ^ (-(Module.finrank ℝ V : ℝ) / 2) : ℝ) *
        Complex.exp (-(1 / (2 * s) : ℝ) * ‖z‖ ^ 2 + I * ⟪t, z⟫) := by
    intro z
    simp only [gaussKernel, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp,
      real_inner_comm z t]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
  simp_rw [e]
  rw [integral_const_mul, h, ← mul_assoc]
  have hpos : 0 < 2 * π * s := by positivity
  rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
  ring_nf
  simp

private lemma gaussMeasure_eq_map {s : ℝ} (hs : 0 < s) :
    (gaussMeasure s : Measure V) = (stdGaussian V).map (fun w => Real.sqrt s • w) := by
  have : Fact (0 < s) := ⟨hs⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_gaussMeasure hs, charFun_map_smul, charFun_stdGaussian, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow (Real.sqrt s), Real.sq_sqrt hs.le]
  ring

private lemma stdGaussian_map_neg : (stdGaussian V).map (fun w => -w) = stdGaussian V := by
  have := stdGaussian_map (E := V) (LinearIsometryEquiv.neg ℝ (E := V))
  simpa using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gaussian smoothing.** For `s : ℝ`, `f : V → E` and `x : V`,
`heat s f x = ∫ f (x + √s • w) ∂(stdGaussian V)(w)`, the expectation of `f (x + √s W)` for a
standard Gaussian vector `W`. For `s ≥ 0` this averages `f` against the Gaussian of mean `x` and
covariance `s · I`; since `√s = 0` for `s ≤ 0`, there it gives `f x` when `E` is complete.
Source: derived here. -/
noncomputable def heat (s : ℝ) (f : V → E) (x : V) : E :=
  ∫ w, f (x + Real.sqrt s • w) ∂stdGaussian V

private lemma integral_gaussKernel_mul {s : ℝ} (hs : 0 < s) {g : V → ℝ} (hg : Continuous g) :
    ∫ z, gaussKernel s z * g z = ∫ w, g (Real.sqrt s • w) ∂stdGaussian V := by
  have h1 : ∫ z, gaussKernel s z * g z = ∫ z, g z ∂(gaussMeasure s : Measure V) := by
    rw [gaussMeasure, integral_withDensity_eq_integral_toReal_smul
      (continuous_gaussKernel s).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (gaussKernel_nonneg hs.le _), smul_eq_mul]
  rw [h1, gaussMeasure_eq_map hs, integral_map (by fun_prop) hg.aestronglyMeasurable]

private lemma integral_comp_neg_stdGaussian {g : V → ℝ} (hg : Continuous g) :
    ∫ w, g (-w) ∂stdGaussian V = ∫ w, g w ∂stdGaussian V := by
  conv_rhs => rw [← stdGaussian_map_neg]
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- Convolution with the Gaussian kernel is Gaussian smoothing. -/
private lemma integral_gaussKernel_mul_sub {s : ℝ} (hs : 0 < s) {f : V → ℝ} (hf : Continuous f)
    (x : V) :
    ∫ z, gaussKernel s z * f (x - z) = heat s f x := by
  rw [integral_gaussKernel_mul hs (by fun_prop), heat]
  have := integral_comp_neg_stdGaussian (V := V) (g := fun w => f (x - Real.sqrt s • w))
    (by fun_prop)
  rw [← this]
  simp [sub_eq_add_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma gaussKernel_eq_heatKernel (s : ℝ) :
    (gaussKernel s : V → ℝ) = HeatKernel.heatKernel V (s / 2) := by
  ext z
  simp only [gaussKernel, HeatKernel.heatKernel]
  rw [show 4 * π * (s / 2) = 2 * π * s by ring, show 4 * (s / 2) = 2 * s by ring]

/-- **Integration against the heat kernel is a Gaussian expectation.** For `t > 0` and continuous
`g : V → ℝ`, `∫ heatKernel V t z * g z dz = 𝔼 g (√(2t) W)` for a standard Gaussian vector `W`: the
heat kernel of `MathlibExt.Analysis.PDE.HeatKernel` (generator `Δ`) is the centred Gaussian density
of covariance `2t · I`. Source: derived here. -/
lemma integral_heatKernel_mul {t : ℝ} (ht : 0 < t) {g : V → ℝ} (hg : Continuous g) :
    ∫ z, HeatKernel.heatKernel V t z * g z = ∫ w, g (Real.sqrt (2 * t) • w) ∂stdGaussian V := by
  rw [show HeatKernel.heatKernel V t = gaussKernel (2 * t) by
    rw [gaussKernel_eq_heatKernel]; congr 1; ring]
  exact integral_gaussKernel_mul (by positivity) hg

/-- **Convolution with the heat kernel is Gaussian smoothing.** For `t > 0`, continuous
`f : V → ℝ` and `x : V`, `∫ heatKernel V t z * f (x - z) dz = heat (2 * t) f x`: the heat kernel
at time `t` has covariance `2t · I`. Source: derived here. -/
lemma integral_heatKernel_mul_sub {t : ℝ} (ht : 0 < t) {f : V → ℝ} (hf : Continuous f) (x : V) :
    ∫ z, HeatKernel.heatKernel V t z * f (x - z) = heat (2 * t) f x := by
  rw [show HeatKernel.heatKernel V t = gaussKernel (2 * t) by
    rw [gaussKernel_eq_heatKernel]; congr 1; ring]
  exact integral_gaussKernel_mul_sub (by positivity) hf x

omit [BorelSpace V] in
lemma heat_zero [CompleteSpace E] (f : V → E) (x : V) : heat 0 f x = f x := by
  simp [heat]

omit [BorelSpace V] in
lemma norm_heat_le {f : V → E} {C : ℝ} (hf : ∀ z, ‖f z‖ ≤ C) (s : ℝ) (x : V) :
    ‖heat s f x‖ ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := stdGaussian V)
    (f := fun w => f (x + Real.sqrt s • w)) (C := C) (ae_of_all _ fun w => hf _)
  simpa [heat] using this

omit [NormedSpace ℝ E] in
lemma integrable_heat_integrand {f : V → E} {C : ℝ} (hfc : Continuous f) (hf : ∀ z, ‖f z‖ ≤ C)
    (s : ℝ) (x : V) : Integrable (fun w => f (x + Real.sqrt s • w)) (stdGaussian V) := by
  refine (integrable_const C).mono' (by fun_prop) (ae_of_all _ fun w => hf _)

lemma heat_add {f g : V → E} {C D : ℝ} (hfc : Continuous f) (hf : ∀ z, ‖f z‖ ≤ C)
    (hgc : Continuous g) (hg : ∀ z, ‖g z‖ ≤ D) (s : ℝ) (x : V) :
    heat s (fun z => f z + g z) x = heat s f x + heat s g x :=
  integral_add (integrable_heat_integrand hfc hf s x) (integrable_heat_integrand hgc hg s x)

omit [BorelSpace V] in
lemma heat_smul (c : ℝ) (f : V → E) (s : ℝ) (x : V) :
    heat s (fun z => c • f z) x = c • heat s f x :=
  integral_smul c _

private lemma heat_sub {f g : V → E} {C D : ℝ} (hfc : Continuous f) (hf : ∀ z, ‖f z‖ ≤ C)
    (hgc : Continuous g) (hg : ∀ z, ‖g z‖ ≤ D) (s : ℝ) (x : V) :
    heat s (fun z => f z - g z) x = heat s f x - heat s g x :=
  integral_sub (integrable_heat_integrand hfc hf s x) (integrable_heat_integrand hgc hg s x)

/-- Differentiation under Gaussian smoothing. -/
private lemma hasFDerivAt_heat {f : V → E} {C₀ C : ℝ} (hfc : Continuous f) (hf₀ : ∀ z, ‖f z‖ ≤ C₀)
    (hd : Differentiable ℝ f) (hdc : Continuous (fderiv ℝ f)) (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ C)
    (s : ℝ) (x : V) : HasFDerivAt (heat s f) (heat s (fderiv ℝ f) x) x := by
  unfold heat
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F' := fun y w => fderiv ℝ f (y + Real.sqrt s • w)) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y => by fun_prop
  · exact integrable_heat_integrand hfc hf₀ s x
  · fun_prop
  · exact ae_of_all _ fun w y _ => hb _
  · exact integrable_const C
  · refine ae_of_all _ fun w y _ => ?_
    have h1 : HasFDerivAt (fun y : V => y + Real.sqrt s • w) (ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id y).add_const _
    have h2 := (hd (y + Real.sqrt s • w)).hasFDerivAt.comp y h1
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2

private lemma fderiv_heat_apply {f : V → ℝ} {C₀ C : ℝ} (hfc : Continuous f) (hf₀ : ∀ z, ‖f z‖ ≤ C₀)
    (hd : Differentiable ℝ f) (hdc : Continuous (fderiv ℝ f)) (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ C)
    (s : ℝ) (x v : V) :
    fderiv ℝ (heat s f) x v = heat s (fun z => fderiv ℝ f z v) x := by
  rw [(hasFDerivAt_heat hfc hf₀ hd hdc hb s x).fderiv, heat,
    ContinuousLinearMap.integral_apply]
  · rfl
  · exact integrable_heat_integrand hdc hb s x

/-- **Joint continuity of Gaussian smoothing.** For continuous `f : V → E` with `‖f z‖ ≤ C` for
every `z`, the map `(s, x) ↦ heat s f x` is continuous on `ℝ × V`. Source: derived here. -/
lemma continuous_heat {f : V → E} {C : ℝ} (hfc : Continuous f) (hf : ∀ z, ‖f z‖ ≤ C) :
    Continuous fun p : ℝ × V => heat p.1 f p.2 := by
  unfold heat
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact fun p => by fun_prop
  · exact fun p => ae_of_all _ fun w => hf _
  · refine ae_of_all _ fun w => ?_
    fun_prop

private lemma stdGaussian_eq_gaussMeasure_one : stdGaussian V = gaussMeasure 1 := by
  rw [gaussMeasure_eq_map one_pos]
  simp

private lemma integral_stdGaussian_eq_kernel (g : V → ℝ) :
    ∫ w, g w ∂stdGaussian V = ∫ w, gaussKernel 1 w * g w := by
  rw [stdGaussian_eq_gaussMeasure_one, gaussMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_gaussKernel 1).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussKernel_nonneg zero_le_one _), smul_eq_mul]

private lemma integrable_kernel_mul_of {g : V → ℝ} (hg : Integrable g (stdGaussian V)) :
    Integrable (fun w => gaussKernel 1 w * g w) := by
  rw [stdGaussian_eq_gaussMeasure_one, gaussMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussKernel 1).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg
  simpa [ENNReal.toReal_ofReal (gaussKernel_nonneg zero_le_one _)] using hg

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma hasFDerivAt_gaussKernel_one (w : V) :
    HasFDerivAt (gaussKernel 1 : V → ℝ) (-(gaussKernel 1 w) • innerSL ℝ w) w := by
  have h1 : HasFDerivAt (fun z : V => -‖z‖ ^ 2 / (2 * 1)) (-(innerSL ℝ w)) w := by
    have := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-1 / (2 * 1) : ℝ)
    convert this using 1
    · ext z; ring
    · ext v; simp [two_smul]; ring
  have h2 := (h1.exp).const_mul ((2 * π * 1) ^ (-(Module.finrank ℝ V : ℝ) / 2))
  unfold gaussKernel
  convert h2 using 1
  ext v
  simp [smul_eq_mul]
  ring

private lemma integrable_norm_stdGaussian : Integrable (fun w : V => ‖w‖) (stdGaussian V) :=
  (IsGaussian.integrable_id (μ := stdGaussian V)).norm

/-- **Gaussian integration by parts** (Stein's identity) for the standard Gaussian. -/
private lemma integral_inner_mul_stdGaussian {h : V → ℝ} {C₀ C₁ : ℝ} (hc : Continuous h)
    (h0 : ∀ z, ‖h z‖ ≤ C₀) (hd : Differentiable ℝ h) (hdc : Continuous (fderiv ℝ h))
    (h1 : ∀ z, ‖fderiv ℝ h z‖ ≤ C₁) (v : V) :
    ∫ w, ⟪w, v⟫ * h w ∂stdGaussian V = ∫ w, fderiv ℝ h w v ∂stdGaussian V := by
  rw [integral_stdGaussian_eq_kernel, integral_stdGaussian_eq_kernel]
  have hG : ∀ w, fderiv ℝ (gaussKernel 1 : V → ℝ) w v = -(gaussKernel 1 w) * ⟪w, v⟫ := by
    intro w
    rw [(hasFDerivAt_gaussKernel_one w).fderiv]
    simp
  -- integrability facts
  have hint1 : Integrable (fun w : V => gaussKernel 1 w * h w) :=
    integrable_kernel_mul_of ((integrable_const C₀).mono' hc.aestronglyMeasurable
      (ae_of_all _ h0))
  have hint2 : Integrable (fun w : V => gaussKernel 1 w * (‖w‖ * ‖v‖ * C₀)) := by
    refine integrable_kernel_mul_of ?_
    exact (integrable_norm_stdGaussian.mul_const ‖v‖).mul_const C₀
  have hint3 : Integrable (fun w : V => gaussKernel 1 w * fderiv ℝ h w v) := by
    refine integrable_kernel_mul_of ((integrable_const (C₁ * ‖v‖)).mono' (by fun_prop) ?_)
    exact ae_of_all _ fun z => ((fderiv ℝ h z).le_opNorm v).trans (by gcongr; exact h1 z)
  have hint4 : Integrable (fun w : V => fderiv ℝ (gaussKernel 1 : V → ℝ) w v * h w) := by
    refine hint2.mono' ?_ ?_
    · simp_rw [hG]
      exact ((continuous_gaussKernel 1).neg.mul (continuous_id.inner continuous_const)).mul
        hc |>.aestronglyMeasurable
    · refine ae_of_all _ fun w => ?_
      rw [hG, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (gaussKernel_nonneg zero_le_one w),
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (gaussKernel_nonneg zero_le_one w)
      exact mul_le_mul (norm_inner_le_norm w v) (h0 w) (norm_nonneg _) (by positivity)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := (gaussKernel 1 : V → ℝ)) (g := h) (v := v) hint4 hint3 hint1
    (fun x _ => (hasFDerivAt_gaussKernel_one x).differentiableAt) (fun x _ => hd x)
  rw [hibp, ← integral_neg]
  congr 1
  ext w
  rw [hG]
  ring

/-- **Heat equation for Gaussian smoothing**: `∂ₛ heat s f = ½ heat s (Δ f)` for `s > 0`,
with the Laplacian written in an orthonormal basis `b`. -/
private lemma hasDerivAt_heat_variance {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {f : V → ℝ} {C₀ C₁ C₂ : ℝ} (hfc : Continuous f) (hf₀ : ∀ z, ‖f z‖ ≤ C₀)
    (hd : Differentiable ℝ f) (hdc : Continuous (fderiv ℝ f)) (hb₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ C₁)
    (hgd : ∀ i, Differentiable ℝ (fun z => fderiv ℝ f z (b i)))
    (hgc : ∀ i, Continuous (fderiv ℝ (fun z => fderiv ℝ f z (b i))))
    (hb₂ : ∀ i z, ‖fderiv ℝ (fun z => fderiv ℝ f z (b i)) z‖ ≤ C₂) {s : ℝ} (hs : 0 < s) (x : V) :
    HasDerivAt (fun σ => heat σ f x)
      ((1 / 2 : ℝ) * heat s (fun z => ∑ i, fderiv ℝ (fun z => fderiv ℝ f z (b i)) z (b i)) x)
      s := by
  set g : ι → V → ℝ := fun i z => fderiv ℝ f z (b i) with hg
  have hgcont : ∀ i, Continuous (g i) := fun i => by simp only [hg]; fun_prop
  have hgb : ∀ i z, ‖g i z‖ ≤ C₁ := fun i z =>
    ((fderiv ℝ f z).le_opNorm (b i)).trans (by rw [b.orthonormal.1 i, mul_one]; exact hb₁ z)
  -- derivative of the integrand in the variance
  set F' : ℝ → V → ℝ := fun σ w => fderiv ℝ f (x + Real.sqrt σ • w) w * (1 / (2 * Real.sqrt σ))
    with hF'
  have hderiv : ∀ σ w, 0 < σ → HasDerivAt (fun σ => f (x + Real.sqrt σ • w)) (F' σ w) σ := by
    intro σ w hσ
    have h1 : HasDerivAt (fun σ : ℝ => x + Real.sqrt σ • w) ((1 / (2 * Real.sqrt σ)) • w) σ := by
      have := ((Real.hasDerivAt_sqrt hσ.ne').smul_const w).const_add x
      simpa using this
    have h2 := (hd (x + Real.sqrt σ • w)).hasFDerivAt.comp_hasDerivAt σ h1
    refine h2.congr_deriv ?_
    simp only [hF', map_smul, smul_eq_mul]
    ring
  have hs2 : 0 < s / 2 := by positivity
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian V)
    (F := fun σ w => f (x + Real.sqrt σ • w)) (F' := F') (x₀ := s)
    (bound := fun w => C₁ * ‖w‖ * (1 / (2 * Real.sqrt (s / 2))))
    (Ioo_mem_nhds (by linarith : s / 2 < s) (by linarith : s < 2 * s))
    (Filter.Eventually.of_forall fun σ => by fun_prop)
    (integrable_heat_integrand hfc hf₀ s x)
    (by simp only [hF']; fun_prop)
    ?_ ?_ ?_
  rotate_left
  · refine ae_of_all _ fun w σ hσ => ?_
    simp only [hF', norm_mul]
    have hσ0 : 0 < σ := hs2.trans hσ.1
    have hsq : Real.sqrt (s / 2) ≤ Real.sqrt σ := Real.sqrt_le_sqrt hσ.1.le
    have hsq0 : 0 < Real.sqrt (s / 2) := Real.sqrt_pos.2 hs2
    have h1 : ‖fderiv ℝ f (x + Real.sqrt σ • w) w‖ ≤ C₁ * ‖w‖ :=
      ((fderiv ℝ f _).le_opNorm w).trans (by gcongr; exact hb₁ _)
    have h2 : ‖1 / (2 * Real.sqrt σ)‖ ≤ 1 / (2 * Real.sqrt (s / 2)) := by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hb₁ 0)
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC₁ (norm_nonneg w))
  · exact (integrable_norm_stdGaussian.const_mul C₁).mul_const _
  · exact ae_of_all _ fun w σ hσ => hderiv σ w (hs2.trans hσ.1)
  have hval : ∫ w, F' s w ∂stdGaussian V =
      (1 / 2 : ℝ) * heat s (fun z => ∑ i, fderiv ℝ (fun z => fderiv ℝ f z (b i)) z (b i)) x := by
    simp only [hF']
    rw [integral_mul_const]
    -- expand `w` in the basis and apply Stein's identity
    have hexp : ∀ w, fderiv ℝ f (x + Real.sqrt s • w) w =
        ∑ i, ⟪w, b i⟫ * g i (x + Real.sqrt s • w) := by
      intro w
      have hx := congrArg (fderiv ℝ f (x + Real.sqrt s • w)) (b.sum_repr' w)
      rw [← hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, real_inner_comm]
    simp_rw [hexp]
    rw [integral_finsetSum]
    swap
    · intro i _
      refine (((integrable_norm_stdGaussian (V := V)).mul_const C₁)).mono' (by fun_prop) ?_
      refine ae_of_all _ fun w => ?_
      rw [norm_mul]
      exact mul_le_mul ((norm_inner_le_norm w (b i)).trans (by rw [b.orthonormal.1 i, mul_one]))
        (hgb i _) (norm_nonneg _) (norm_nonneg _)
    have hstein : ∀ i, ∫ w, ⟪w, b i⟫ * g i (x + Real.sqrt s • w) ∂stdGaussian V =
        Real.sqrt s * ∫ w, fderiv ℝ (fun z => fderiv ℝ f z (b i)) (x + Real.sqrt s • w) (b i)
          ∂stdGaussian V := by
      intro i
      have hhd : ∀ w, HasFDerivAt (fun w => g i (x + Real.sqrt s • w))
          (Real.sqrt s • fderiv ℝ (g i) (x + Real.sqrt s • w)) w := by
        intro w
        have h1 : HasFDerivAt (fun w : V => x + Real.sqrt s • w)
            (Real.sqrt s • ContinuousLinearMap.id ℝ V) w := by
          have := ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul (Real.sqrt s)).const_add x
          simpa using this
        have := (hgd i (x + Real.sqrt s • w)).hasFDerivAt.comp w h1
        refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        simp [hg]
      rw [integral_inner_mul_stdGaussian (C₀ := C₁) (C₁ := Real.sqrt s * C₂) (by fun_prop)
        (fun z => hgb i _) (fun w => (hhd w).differentiableAt) ?_ ?_ (b i)]
      · rw [← integral_const_mul]
        congr 1; ext w
        rw [(hhd w).fderiv]
        simp [hg]
      · have : fderiv ℝ (fun w => g i (x + Real.sqrt s • w)) =
            fun w => Real.sqrt s • fderiv ℝ (g i) (x + Real.sqrt s • w) := by
          ext w : 1; exact (hhd w).fderiv
        rw [this]
        exact ((hgc i).comp (show Continuous fun w : V => x + Real.sqrt s • w by
          fun_prop)).const_smul
          (Real.sqrt s)
      · intro z
        rw [(hhd z).fderiv, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hb₂ i _) (Real.sqrt_nonneg _)
    simp_rw [hstein]
    rw [← Finset.mul_sum, ← integral_finsetSum]
    swap
    · intro i _
      exact (integrable_const C₂).mono' (by fun_prop) (ae_of_all _ fun w =>
        ((fderiv ℝ _ _).le_opNorm (b i)).trans (by rw [b.orthonormal.1 i, mul_one]; exact hb₂ i _))
    rw [heat]
    have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    field_simp
  rw [← hval]
  exact hmain.2

/-- Sum of independent centred Gaussians: `aW + bW' ∼ √(a² + b²) W`. -/
private lemma conv_map_smul_stdGaussian (a b : ℝ) :
    ((stdGaussian V).map (fun w => a • w)) ∗ ((stdGaussian V).map (fun w => b • w)) =
      (stdGaussian V).map (fun w => Real.sqrt (a ^ 2 + b ^ 2) • w) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv, charFun_map_smul, charFun_map_smul, charFun_map_smul, charFun_stdGaussian,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have e : ∀ c : ℝ, ((‖c • t‖ : ℝ) : ℂ) ^ 2 = ((c ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) := by
    intro c
    rw [← Complex.ofReal_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [e, e, e, Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
  push_cast
  ring

private lemma integral_integral_stdGaussian {g : V → E} {C : ℝ} (hgc : Continuous g)
    (hg : ∀ z, ‖g z‖ ≤ C) (a b : ℝ) :
    ∫ w, ∫ v, g (a • w + b • v) ∂stdGaussian V ∂stdGaussian V =
      ∫ u, g (Real.sqrt (a ^ 2 + b ^ 2) • u) ∂stdGaussian V := by
  have hint : Integrable g (((stdGaussian V).map (fun w => a • w)) ∗
      ((stdGaussian V).map (fun w => b • w))) :=
    (integrable_const C).mono' hgc.aestronglyMeasurable (ae_of_all _ hg)
  have h := integral_conv hint
  rw [conv_map_smul_stdGaussian, integral_map (by fun_prop) hgc.aestronglyMeasurable] at h
  rw [h, integral_map (by fun_prop)]
  · congr 1; ext w
    rw [integral_map (by fun_prop) (by fun_prop)]
  · refine (Continuous.aestronglyMeasurable ?_)
    exact continuous_of_dominated (bound := fun _ => C) (fun x => by fun_prop)
      (fun x => ae_of_all _ fun v => hg _) (integrable_const C)
      (ae_of_all _ fun v => by fun_prop)

/-- **Semigroup law of Gaussian smoothing.** For continuous `f : V → E` with `‖f z‖ ≤ C` for every
`z`, and `s, s' ≥ 0`, `heat s (heat s' f) x = heat (s + s') f x` for every `x`.
Source: derived here. -/
lemma heat_heat {f : V → E} {C : ℝ} (hfc : Continuous f) (hf : ∀ z, ‖f z‖ ≤ C) {s s' : ℝ}
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (x : V) :
    heat s (heat s' f) x = heat (s + s') f x := by
  have h := integral_integral_stdGaussian (V := V) (g := fun z => f (x + z)) (by fun_prop)
    (fun z => hf _) (Real.sqrt s) (Real.sqrt s')
  rw [Real.sq_sqrt hs, Real.sq_sqrt hs'] at h
  simp only [heat, ← h, add_assoc]

section BddSmooth

open scoped ContDiff

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Bounded smooth functions.** `BddSmooth f` says that `f : W → ℝ` is `C^∞` and that each
iterated derivative `iteratedFDeriv ℝ k f` is bounded on `W`. Source: derived here. -/
def BddSmooth (f : W → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C

namespace BddSmooth

variable {f g : W → ℝ}

lemma continuous (hf : BddSmooth f) : Continuous f := hf.1.continuous

lemma differentiable (hf : BddSmooth f) : Differentiable ℝ f :=
  hf.1.differentiable (by simp)

lemma continuous_fderiv (hf : BddSmooth f) : Continuous (fderiv ℝ f) :=
  hf.1.continuous_fderiv (by simp)

lemma bound (hf : BddSmooth f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 0
  exact ⟨C, fun x => by simpa [norm_iteratedFDeriv_zero] using hC x⟩

lemma fderiv_bound (hf : BddSmooth f) : ∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 1
  exact ⟨C, fun x => by simpa [norm_iteratedFDeriv_one] using hC x⟩

-- Directional derivatives of bounded smooth functions are bounded smooth.
lemma dir (hf : BddSmooth f) (v : W) : BddSmooth fun z => fderiv ℝ f z v := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf.1).2
  have hcomp : (fun z => fderiv ℝ f z v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f := rfl
  refine ⟨?_, fun k => ?_⟩
  · rw [hcomp]; exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfd
  · obtain ⟨C, hC⟩ := hf.2 (k + 1)
    refine ⟨‖v‖ * C, fun x => ?_⟩
    rw [hcomp]
    calc ‖iteratedFDeriv ℝ k ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) x‖
        ≤ ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
          (ContinuousLinearMap.apply ℝ ℝ v).norm_iteratedFDeriv_comp_left
            (hfd.contDiffAt) (by exact_mod_cast le_top)
      _ ≤ ‖v‖ * C := by
          gcongr
          · exact (ContinuousLinearMap.apply ℝ ℝ v).opNorm_le_bound (norm_nonneg _)
              (fun L => by rw [mul_comm]; exact L.le_opNorm v)
          · rw [norm_iteratedFDeriv_fderiv]; exact hC x

lemma add (hf : BddSmooth f) (hg : BddSmooth g) : BddSmooth fun z => f z + g z := by
  refine ⟨hf.1.add hg.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  obtain ⟨D, hD⟩ := hg.2 k
  refine ⟨C + D, fun x => ?_⟩
  change ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ C + D
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.1.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))

lemma const_mul (c : ℝ) (hf : BddSmooth f) : BddSmooth fun z => c * f z := by
  refine ⟨contDiff_const.mul hf.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨‖c‖ * C, fun x => ?_⟩
  change ‖iteratedFDeriv ℝ k (c • f) x‖ ≤ ‖c‖ * C
  rw [iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul]
  gcongr
  exact hC x

lemma neg (hf : BddSmooth f) : BddSmooth fun z => -f z := by
  simpa using hf.const_mul (-1)

lemma sub (hf : BddSmooth f) (hg : BddSmooth g) : BddSmooth fun z => f z - g z := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma const (c : ℝ) : BddSmooth fun _ : W => c := by
  refine ⟨contDiff_const, fun k => ⟨‖c‖, fun x => ?_⟩⟩
  rcases k with _ | k
  · simp
  · rw [iteratedFDeriv_const_of_ne (by simp)]; simp

lemma mul (hf : BddSmooth f) (hg : BddSmooth g) : BddSmooth fun z => f z * g z := by
  refine ⟨hf.1.mul hg.1, fun k => ?_⟩
  choose C hC using hf.2
  choose D hD using hg.2
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C i * D (k - i), fun x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hC0 : 0 ≤ C i := (norm_nonneg _).trans (hC i x)
  gcongr
  · exact hC i x
  · exact hD _ x

end BddSmooth

end BddSmooth

/-- A mean-value bound on `[0, s]` needing derivatives only on the interior. -/
private lemma abs_sub_le_of_deriv_bound {g g' : ℝ → ℝ} {s B : ℝ} (hs : 0 ≤ s) (hgc : Continuous g)
    (hd : ∀ σ, 0 < σ → σ < s → HasDerivAt g (g' σ) σ) (hB : ∀ σ, 0 < σ → σ < s → |g' σ| ≤ B) :
    |g s - g 0| ≤ B * s := by
  rcases hs.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨c, hc, hgc'⟩ := exists_hasDerivAt_eq_slope g g' h hgc.continuousOn
    (fun σ hσ => hd σ hσ.1 hσ.2)
  rw [sub_zero] at hgc'
  have : g s - g 0 = g' c * s := by rw [hgc']; field_simp
  rw [this, abs_mul, abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (hB c hc.1 hc.2) h.le

section Laplacian

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

-- The Laplacian written in the orthonormal basis `b`.
private noncomputable def lapB (f : V → ℝ) (z : V) : ℝ :=
  ∑ i, fderiv ℝ (fun z => fderiv ℝ f z (b i)) z (b i)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma BddSmooth.lapB_closed {f : V → ℝ} (hf : BddSmooth f) : BddSmooth (lapB b f) := by
  classical
  unfold lapB
  have : ∀ t : Finset ι,
      BddSmooth fun z => ∑ i ∈ t, fderiv ℝ (fun z => fderiv ℝ f z (b i)) z (b i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using BddSmooth.const (W := V) 0
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hf.dir (b a)).dir (b a)).add ih
  exact this Finset.univ

variable {b}

private lemma BddSmooth.hasDerivAt_heat {f : V → ℝ} (hf : BddSmooth f) {s : ℝ} (hs : 0 < s)
    (x : V) :
    HasDerivAt (fun σ => heat σ f x) ((1 / 2 : ℝ) * heat s (lapB b f) x) s := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  choose C₂ hC₂ using fun i => (hf.dir (b i)).fderiv_bound
  set C : ℝ := ∑ i, |C₂ i| with hC
  refine hasDerivAt_heat_variance b (C₂ := C) hf.continuous hC₀ hf.differentiable
    hf.continuous_fderiv hC₁ (fun i => (hf.dir (b i)).differentiable)
    (fun i => (hf.dir (b i)).continuous_fderiv) (fun i z => ?_) hs x
  refine (hC₂ i z).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |C₂ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

private lemma BddSmooth.continuous_heat_variance {f : V → ℝ} (hf : BddSmooth f) (x : V) :
    Continuous fun σ => heat σ f x := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  exact (continuous_heat hf.continuous hC₀).comp (continuous_id.prodMk continuous_const)

/-- First-order Gaussian-smoothing bound. -/
private lemma BddSmooth.abs_heat_sub_le' {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB b f z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    |heat s f x - f x| ≤ K / 2 * s := by
  have h := abs_sub_le_of_deriv_bound (g := fun σ => heat σ f x)
    (g' := fun σ => (1 / 2 : ℝ) * heat σ (lapB b f) x) (B := K / 2) hs
    (hf.continuous_heat_variance x)
    (fun σ hσ _ => hf.hasDerivAt_heat hσ x) (fun σ _ _ => ?_)
  · simpa [heat_zero] using h
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_heat_le (s := σ) (x := x) (f := lapB b f) (C := K) (fun z => by
      rw [Real.norm_eq_abs]; exact hK z)
    rw [Real.norm_eq_abs] at this
    linarith

/-- Second-order Gaussian-smoothing bound. -/
private lemma BddSmooth.abs_heat_sub_sub_le' {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB b (lapB b f) z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    |heat s f x - f x - s / 2 * lapB b f x| ≤ K / 4 * s ^ 2 := by
  have h := abs_sub_le_of_deriv_bound (g := fun σ => heat σ f x - f x - σ / 2 * lapB b f x)
    (g' := fun σ => (1 / 2 : ℝ) * (heat σ (lapB b f) x - lapB b f x)) (B := K / 4 * s) hs
    (((hf.continuous_heat_variance x).sub continuous_const).sub
      ((continuous_id.div_const 2).mul continuous_const))
    (fun σ hσ _ => ?_) (fun σ hσ hσs => ?_)
  · simp only [heat_zero, sub_self, zero_div, zero_mul, sub_zero] at h
    calc _ ≤ K / 4 * s * s := h
      _ = K / 4 * s ^ 2 := by ring
  · have h1 := ((hf.hasDerivAt_heat (b := b) hσ x).sub_const (f x)).sub
      ((hasDerivAt_id σ).div_const 2 |>.mul_const (lapB b f x))
    exact h1.congr_deriv (by simp; ring)
  · have h2 := (hf.lapB_closed b).abs_heat_sub_le' hK hσ.le x
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK x)
    nlinarith

/-- Third-order Gaussian-smoothing bound. -/
private lemma BddSmooth.abs_heat_sub_sub_sub_le' {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB b (lapB b (lapB b f)) z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    |heat s f x - f x - s / 2 * lapB b f x - s ^ 2 / 8 * lapB b (lapB b f) x| ≤ K / 8 * s ^ 3 := by
  have h := abs_sub_le_of_deriv_bound
    (g := fun σ => heat σ f x - f x - σ / 2 * lapB b f x - σ ^ 2 / 8 * lapB b (lapB b f) x)
    (g' := fun σ => (1 / 2 : ℝ) * (heat σ (lapB b f) x - lapB b f x -
      σ / 2 * lapB b (lapB b f) x)) (B := K / 8 * s ^ 2) hs
    ((((hf.continuous_heat_variance x).sub continuous_const).sub
      ((continuous_id.div_const 2).mul continuous_const)).sub
      (((continuous_id.pow 2).div_const 8).mul continuous_const))
    (fun σ hσ _ => ?_) (fun σ hσ hσs => ?_)
  · simp only [heat_zero, sub_self, zero_div, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h
    calc _ ≤ K / 8 * s ^ 2 * s := h
      _ = K / 8 * s ^ 3 := by ring
  · have h1 := (((hf.hasDerivAt_heat (b := b) hσ x).sub_const (f x)).sub
      ((hasDerivAt_id σ).div_const 2 |>.mul_const (lapB b f x))).sub
      (((hasDerivAt_pow 2 σ).div_const 8).mul_const (lapB b (lapB b f) x))
    exact h1.congr_deriv (by simp; ring)
  · have h2 := (hf.lapB_closed b).abs_heat_sub_sub_le' hK hσ.le x
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK x)
    have : σ ^ 2 ≤ s ^ 2 := by gcongr
    nlinarith

/-- Stein's identity along a scaled Gaussian: `𝔼 Df(z + √s W)(W) = √s 𝔼 Δf(z + √s W)`. -/
private lemma BddSmooth.integral_fderiv_self {f : V → ℝ} (hf : BddSmooth f) (s : ℝ) (z : V) :
    ∫ w, fderiv ℝ f (z + Real.sqrt s • w) w ∂stdGaussian V =
      Real.sqrt s * heat s (lapB b f) z := by
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  set g : ι → V → ℝ := fun i z => fderiv ℝ f z (b i) with hg
  have hgb : ∀ i z, ‖g i z‖ ≤ C₁ := fun i z =>
    ((fderiv ℝ f z).le_opNorm (b i)).trans (by rw [b.orthonormal.1 i, mul_one]; exact hC₁ z)
  have hexp : ∀ w, fderiv ℝ f (z + Real.sqrt s • w) w =
      ∑ i, ⟪w, b i⟫ * g i (z + Real.sqrt s • w) := by
    intro w
    have hx := congrArg (fderiv ℝ f (z + Real.sqrt s • w)) (b.sum_repr' w)
    rw [← hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]
  simp_rw [hexp]
  rw [integral_finsetSum]
  swap
  · intro i _
    refine (((integrable_norm_stdGaussian (V := V)).mul_const C₁)).mono'
      ((continuous_id.inner continuous_const).mul ((hf.dir (b i)).continuous.comp
        (continuous_const.add (continuous_const.smul continuous_id)))).aestronglyMeasurable ?_
    refine ae_of_all _ fun w => ?_
    rw [norm_mul]
    exact mul_le_mul ((norm_inner_le_norm w (b i)).trans (by rw [b.orthonormal.1 i, mul_one]))
      (hgb i _) (norm_nonneg _) (norm_nonneg _)
  have hstein : ∀ i, ∫ w, ⟪w, b i⟫ * g i (z + Real.sqrt s • w) ∂stdGaussian V =
      Real.sqrt s * ∫ w, fderiv ℝ (fun z => fderiv ℝ f z (b i)) (z + Real.sqrt s • w) (b i)
        ∂stdGaussian V := by
    intro i
    have hgi := hf.dir (b i)
    obtain ⟨C₂, hC₂⟩ := hgi.fderiv_bound
    have hhd : ∀ w, HasFDerivAt (fun w => g i (z + Real.sqrt s • w))
        (Real.sqrt s • fderiv ℝ (g i) (z + Real.sqrt s • w)) w := by
      intro w
      have h1 : HasFDerivAt (fun w : V => z + Real.sqrt s • w)
          (Real.sqrt s • ContinuousLinearMap.id ℝ V) w := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul (Real.sqrt s)).const_add z
        simpa using this
      have := (hgi.differentiable (z + Real.sqrt s • w)).hasFDerivAt.comp w h1
      refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [hg]
    rw [integral_inner_mul_stdGaussian (h := fun w => g i (z + Real.sqrt s • w)) (C₀ := C₁)
      (C₁ := Real.sqrt s * C₂) (hgi.continuous.comp (by fun_prop)) (fun z => hgb i _)
      (fun w => (hhd w).differentiableAt) ?_ ?_ (b i)]
    · rw [← integral_const_mul]
      congr 1; ext w
      rw [(hhd w).fderiv]
      simp [hg]
    · have : fderiv ℝ (fun w => g i (z + Real.sqrt s • w)) =
          fun w => Real.sqrt s • fderiv ℝ (g i) (z + Real.sqrt s • w) := by
        ext w : 1; exact (hhd w).fderiv
      rw [this]
      exact (hgi.continuous_fderiv.comp (show Continuous fun w : V => z + Real.sqrt s • w by
        fun_prop)).const_smul (Real.sqrt s)
    · intro w
      rw [(hhd w).fderiv]
      refine ((fderiv ℝ (g i) (z + Real.sqrt s • w)).opNorm_smul_le (Real.sqrt s)).trans ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hC₂ _) (Real.sqrt_nonneg _)
  simp_rw [hstein]
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · rfl
  · intro i _
    obtain ⟨C₂, hC₂⟩ := (hf.dir (b i)).fderiv_bound
    exact (integrable_const C₂).mono'
      (((hf.dir (b i)).dir (b i)).continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun w => ((fderiv ℝ _ _).le_opNorm (b i)).trans
        (by rw [b.orthonormal.1 i, mul_one]; exact hC₂ _))

-- The spatial derivative of Gaussian smoothing, for bounded smooth data.
lemma BddSmooth.hasFDerivAt_heat {f : V → ℝ} (hf : BddSmooth f) (s : ℝ) (x : V) :
    HasFDerivAt (heat s f) (heat s (fderiv ℝ f) x) x := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  exact MathlibExt.Analysis.PDE.GaussianSmoothing.hasFDerivAt_heat hf.continuous hC₀
    hf.differentiable hf.continuous_fderiv hC₁ s x

private lemma BddSmooth.fderiv_heat_apply {f : V → ℝ} (hf : BddSmooth f) (s : ℝ) (x v : V) :
    fderiv ℝ (heat s f) x v = heat s (fun z => fderiv ℝ f z v) x := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  exact MathlibExt.Analysis.PDE.GaussianSmoothing.fderiv_heat_apply hf.continuous hC₀
    hf.differentiable hf.continuous_fderiv hC₁ s x v

-- Gaussian smoothing is Lipschitz with the bound of the derivative.
lemma BddSmooth.abs_heat_sub_heat_le {f : V → ℝ} (hf : BddSmooth f) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ f z‖ ≤ C) (s : ℝ) (a c : V) :
    |heat s f a - heat s f c| ≤ C * ‖a - c‖ := by
  have hd : ∀ x ∈ (Set.univ : Set V), HasFDerivWithinAt (heat s f) (heat s (fderiv ℝ f) x)
      Set.univ x := fun x _ => (hf.hasFDerivAt_heat s x).hasFDerivWithinAt
  have hb : ∀ x ∈ (Set.univ : Set V), ‖heat s (fderiv ℝ f) x‖ ≤ C := fun x _ =>
    norm_heat_le hC s x
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb (Set.mem_univ c)
    (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- Dependence of Gaussian smoothing on the variance. -/
private lemma BddSmooth.abs_heat_sub_heat_variance_le' {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB b f z| ≤ K) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (z : V) :
    |heat a f z - heat c f z| ≤ K / 2 * |a - c| := by
  wlog hac : c ≤ a generalizing a c
  · have := this hc ha (le_of_not_ge hac)
    rw [abs_sub_comm, abs_sub_comm a c]; exact this
  have h := abs_sub_le_of_deriv_bound (g := fun σ => heat (c + σ) f z)
    (g' := fun σ => (1 / 2 : ℝ) * heat (c + σ) (lapB b f) z) (B := K / 2) (sub_nonneg.2 hac)
    ((hf.continuous_heat_variance z).comp (continuous_const.add continuous_id))
    (fun σ hσ _ => ?_) (fun σ _ _ => ?_)
  · simpa [abs_of_nonneg (sub_nonneg.2 hac)] using h
  · exact HasDerivAt.congr_deriv ((hf.hasDerivAt_heat (b := b) (by linarith : 0 < c + σ) z).comp
      σ ((hasDerivAt_id σ).const_add c)) (by simp)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_heat_le (s := c + σ) (x := z) (f := lapB b f) (C := K) (fun z => by
      rw [Real.norm_eq_abs]; exact hK z)
    rw [Real.norm_eq_abs] at this
    linarith

/-- **Derivative along the Mehler curve** `θ ↦ heat (δ(1-θ²)) f (y + θ v)` for `0 < θ < 1`. -/
private lemma BddSmooth.hasDerivAt_heat_mehler' {f : V → ℝ} (hf : BddSmooth f) {δ : ℝ} (hδ : 0 < δ)
    (y v : V) {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ < 1) :
    HasDerivAt (fun θ => heat (δ * (1 - θ ^ 2)) f (y + θ • v))
      (heat (δ * (1 - θ₀ ^ 2)) (fun z => fderiv ℝ f z v) (y + θ₀ • v) -
        δ * θ₀ * heat (δ * (1 - θ₀ ^ 2)) (lapB b f) (y + θ₀ • v)) θ₀ := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  set sv : ℝ → ℝ := fun θ => δ * (1 - θ ^ 2) with hsv
  set cf : ℝ → ℝ := fun θ => -(δ * θ) / Real.sqrt (sv θ) with hcf
  set F' : ℝ → V → ℝ := fun θ w =>
    fderiv ℝ f (y + θ • v + Real.sqrt (sv θ) • w) (v + cf θ • w) with hF'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = θ₀ / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + θ₀) / 2 := ⟨_, rfl⟩
  have hc1 : c < 1 := by rw [hc]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have hsmin : 0 < δ * (1 - c ^ 2) := mul_pos hδ (by nlinarith)
  have hsv_pos : ∀ θ ∈ Set.Ioo a c, δ * (1 - c ^ 2) ≤ sv θ := by
    intro θ hθ
    have ha0 : 0 < a := by rw [ha]; linarith
    simp only [hsv]
    have : θ ^ 2 ≤ c ^ 2 := by nlinarith [hθ.1, hθ.2]
    nlinarith
  have hderiv : ∀ θ ∈ Set.Ioo a c, ∀ w,
      HasDerivAt (fun θ => f (y + θ • v + Real.sqrt (sv θ) • w)) (F' θ w) θ := by
    intro θ hθ w
    have hs0 : 0 < sv θ := hsmin.trans_le (hsv_pos θ hθ)
    have hsd : HasDerivAt sv (δ * -(2 * θ)) θ := by
      have := ((hasDerivAt_pow 2 θ).const_sub 1).const_mul δ
      exact this.congr_deriv (by simp)
    have hsq : HasDerivAt (fun θ => Real.sqrt (sv θ)) (cf θ) θ := by
      have := (Real.hasDerivAt_sqrt hs0.ne').comp θ hsd
      refine this.congr_deriv ?_
      simp only [hcf]
      have : Real.sqrt (sv θ) ≠ 0 := (Real.sqrt_pos.2 hs0).ne'
      field_simp
    have hp : HasDerivAt (fun θ : ℝ => y + θ • v + Real.sqrt (sv θ) • w) (v + cf θ • w) θ := by
      refine ((((hasDerivAt_id θ).smul_const v).const_add y).add
        (hsq.smul_const w)).congr_deriv ?_
      simp
    exact (hf.differentiable _).hasFDerivAt.comp_hasDerivAt θ hp
  have hcb : ∀ θ ∈ Set.Ioo a c, |cf θ| ≤ δ / Real.sqrt (δ * (1 - c ^ 2)) := by
    intro θ hθ
    have ha0 : 0 < a := by rw [ha]; linarith
    have hθ0 : 0 < θ := ha0.trans hθ.1
    have hθ1 : θ < 1 := hθ.2.trans hc1
    simp only [hcf, abs_div, abs_neg, abs_mul, abs_of_pos hδ, abs_of_pos hθ0,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (δ * (1 - c ^ 2)) ≤ Real.sqrt (sv θ) :=
      Real.sqrt_le_sqrt (hsv_pos θ hθ)
    have hsq0 : 0 < Real.sqrt (δ * (1 - c ^ 2)) := Real.sqrt_pos.2 hsmin
    calc δ * θ / Real.sqrt (sv θ) ≤ δ * 1 / Real.sqrt (δ * (1 - c ^ 2)) := by
          gcongr
    _ = _ := by ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian V)
    (F := fun θ w => f (y + θ • v + Real.sqrt (sv θ) • w)) (F' := F') (x₀ := θ₀)
    (bound := fun w => C₁ * (‖v‖ + δ / Real.sqrt (δ * (1 - c ^ 2)) * ‖w‖))
    (Ioo_mem_nhds (a := a) (b := c) (by rw [ha]; linarith) (by rw [hc]; linarith))
    (Filter.Eventually.of_forall fun θ => by
      exact (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((integrable_const C₀).mono' (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun w => hC₀ _))
    ((hf.continuous_fderiv.comp (by fun_prop)).clm_apply (by fun_prop)).aestronglyMeasurable
    ?_ ?_ ?_
  rotate_left
  · refine ae_of_all _ fun w θ hθ => ?_
    simp only [hF']
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    refine mul_le_mul (hC₁ _) ?_ (norm_nonneg _) hC₁0
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hcb θ hθ) (norm_nonneg _)
  · exact ((integrable_const ‖v‖).add (integrable_norm_stdGaussian.const_mul _)).const_mul _
  · exact ae_of_all _ fun w θ hθ => hderiv θ hθ w
  have hs0 : 0 < sv θ₀ := mul_pos hδ (by nlinarith)
  have hval : ∫ w, F' θ₀ w ∂stdGaussian V =
      heat (δ * (1 - θ₀ ^ 2)) (fun z => fderiv ℝ f z v) (y + θ₀ • v) -
        δ * θ₀ * heat (δ * (1 - θ₀ ^ 2)) (lapB b f) (y + θ₀ • v) := by
    simp only [hF', map_add, map_smul, smul_eq_mul]
    rw [integral_add, integral_const_mul, hf.integral_fderiv_self (b := b)]
    · simp only [hcf]
      have hsq : Real.sqrt (sv θ₀) ≠ 0 := (Real.sqrt_pos.2 hs0).ne'
      have e1 : ∫ w, fderiv ℝ f (y + θ₀ • v + Real.sqrt (sv θ₀) • w) v ∂stdGaussian V =
          heat (sv θ₀) (fun z => fderiv ℝ f z v) (y + θ₀ • v) := rfl
      rw [e1, show δ * (1 - θ₀ ^ 2) = sv θ₀ from rfl]
      generalize heat (sv θ₀) (lapB b f) (y + θ₀ • v) = A
      generalize heat (sv θ₀) (fun z => fderiv ℝ f z v) (y + θ₀ • v) = B
      field_simp
      ring
    · exact (integrable_const (C₁ * ‖v‖)).mono'
        ((hf.dir v).continuous.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun w => ((fderiv ℝ f _).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _)))
    · refine Integrable.const_mul ?_ _
      exact (integrable_norm_stdGaussian.const_mul C₁).mono'
        ((hf.continuous_fderiv.comp (by fun_prop)).clm_apply continuous_id).aestronglyMeasurable
        (ae_of_all _ fun w => ((fderiv ℝ f _).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg _)))
  rw [← hval]
  exact hmain.2

/-- First-order variance increment with a second-order remainder: for `0 ≤ c ≤ a`,
`|heat a f - heat c f - (a - c)/2 Δf| ≤ K/4 · a · (a - c)` when `|Δ²f| ≤ K`. -/
private lemma BddSmooth.abs_heat_sub_heat_sub_le' {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB b (lapB b f) z| ≤ K) {a c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (z : V) :
    |heat a f z - heat c f z - (a - c) / 2 * lapB b f z| ≤ K / 4 * a * (a - c) := by
  have h := abs_sub_le_of_deriv_bound (g := fun σ => heat (c + σ) f z - σ / 2 * lapB b f z)
    (g' := fun σ => (1 / 2 : ℝ) * (heat (c + σ) (lapB b f) z - lapB b f z)) (B := K / 4 * a)
    (sub_nonneg.2 hca)
    (((hf.continuous_heat_variance z).comp (continuous_const.add continuous_id)).sub
      ((continuous_id.div_const 2).mul continuous_const)) (fun σ hσ _ => ?_) (fun σ hσ hσs => ?_)
  · simp only [add_sub_cancel, add_zero, zero_div, zero_mul, sub_zero] at h
    calc _ = |heat a f z - (a - c) / 2 * lapB b f z - heat c f z| := by ring_nf
      _ ≤ K / 4 * a * (a - c) := h
  · have h1 := ((hf.hasDerivAt_heat (b := b) (by linarith : 0 < c + σ) z).comp σ
      ((hasDerivAt_id σ).const_add c)).sub ((hasDerivAt_id σ).div_const 2 |>.mul_const
        (lapB b f z))
    exact h1.congr_deriv (by simp; ring)
  · have h2 := (hf.lapB_closed b).abs_heat_sub_le' hK (by linarith : 0 ≤ c + σ) z
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK z)
    have : c + σ ≤ a := by linarith
    nlinarith

end Laplacian

section MathlibLaplacian

/-! ### Statements with Mathlib's Laplacian `Δ` -/

omit [MeasurableSpace V] [BorelSpace V] in
private lemma laplacian_eq_lapB {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {f : V → ℝ}
    (hf : ContDiff ℝ 2 f) : Δ f = lapB b f := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  ext x
  unfold lapB
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x (hfd x).hasFDerivAt
  rw [show (fun z => fderiv ℝ f z (b i)) =
    (ContinuousLinearMap.apply ℝ ℝ (b i)) ∘ fderiv ℝ f from rfl, h.fderiv, iteratedFDeriv_two_apply]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The Laplacian in an orthonormal basis.** Let `b` be an orthonormal basis of the
finite-dimensional real inner product space `V` and let `f : V → ℝ` be `C²`. Then for every `x`,
`Δ f x = ∑ᵢ ∂_{bᵢ} (∂_{bᵢ} f) x`, the sum over the basis of the iterated directional derivatives
`fderiv ℝ (fun z => fderiv ℝ f z (b i)) x (b i)`. Source: derived here. -/
theorem laplacian_eq_sum_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {f : V → ℝ} (hf : ContDiff ℝ 2 f) (x : V) :
    Δ f x = ∑ i, fderiv ℝ (fun z => fderiv ℝ f z (b i)) x (b i) :=
  congrFun (laplacian_eq_lapB b hf) x

omit [MeasurableSpace V] [BorelSpace V] in
private lemma BddSmooth.laplacian_eq {f : V → ℝ} (hf : BddSmooth f) :
    Δ f = lapB (stdOrthonormalBasis ℝ V) f :=
  laplacian_eq_lapB _ (contDiff_infty.1 hf.1 2)

omit [MeasurableSpace V] [BorelSpace V] in
-- The Laplacian of a bounded smooth function is bounded smooth.
lemma BddSmooth.laplacian {f : V → ℝ} (hf : BddSmooth f) : BddSmooth (Δ f) := by
  rw [hf.laplacian_eq]
  exact hf.lapB_closed _

/-- **First-order Taylor bound for Gaussian smoothing.** Let `f : V → ℝ` be smooth with every
iterated derivative bounded (`BddSmooth f`), and let `|Δ f z| ≤ K` for every `z`. Then for every
`s ≥ 0` and every `x`, `|heat s f x - f x| ≤ K / 2 · s`. Source: derived here. -/
lemma BddSmooth.abs_heat_sub_le {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |Δ f z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    |heat s f x - f x| ≤ K / 2 * s := by
  rw [hf.laplacian_eq] at hK
  exact hf.abs_heat_sub_le' hK hs x

/-- **Second-order Taylor bound for Gaussian smoothing.** Let `f : V → ℝ` be smooth with every
iterated derivative bounded (`BddSmooth f`), and let `|Δ (Δ f) z| ≤ K` for every `z`. Then for
every `s ≥ 0` and every `x`, `|heat s f x - f x - s / 2 · Δ f x| ≤ K / 4 · s²`.
Source: derived here. -/
lemma BddSmooth.abs_heat_sub_sub_le {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |Δ (Δ f) z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    |heat s f x - f x - s / 2 * Δ f x| ≤ K / 4 * s ^ 2 := by
  rw [hf.laplacian_eq, (hf.lapB_closed (stdOrthonormalBasis ℝ V)).laplacian_eq] at hK
  rw [hf.laplacian_eq]
  exact hf.abs_heat_sub_sub_le' hK hs x

/-- **Third-order Taylor bound for Gaussian smoothing.** Let `f : V → ℝ` be smooth with every
iterated derivative bounded (`BddSmooth f`), and let `|Δ (Δ (Δ f)) z| ≤ K` for every `z`. Then
for every `s ≥ 0` and every `x`,
`|heat s f x - f x - s / 2 · Δ f x - s² / 8 · Δ (Δ f) x| ≤ K / 8 · s³`. Source: derived here. -/
lemma BddSmooth.abs_heat_sub_sub_sub_le {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |Δ (Δ (Δ f)) z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : V) :
    |heat s f x - f x - s / 2 * Δ f x - s ^ 2 / 8 * Δ (Δ f) x| ≤ K / 8 * s ^ 3 := by
  have h1 := hf.lapB_closed (stdOrthonormalBasis ℝ V)
  rw [hf.laplacian_eq, h1.laplacian_eq,
    (h1.lapB_closed (stdOrthonormalBasis ℝ V)).laplacian_eq] at hK
  rw [hf.laplacian_eq, h1.laplacian_eq]
  exact hf.abs_heat_sub_sub_sub_le' hK hs x

/-- **Gaussian smoothing is Lipschitz in the variance.** Let `f : V → ℝ` be smooth with every
iterated derivative bounded (`BddSmooth f`), and let `|Δ f z| ≤ K` for every `z`. Then for all
`a, c ≥ 0` and every `z`, `|heat a f z - heat c f z| ≤ K / 2 · |a - c|`. Source: derived here. -/
lemma BddSmooth.abs_heat_sub_heat_variance_le {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |Δ f z| ≤ K) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (z : V) :
    |heat a f z - heat c f z| ≤ K / 2 * |a - c| := by
  rw [hf.laplacian_eq] at hK
  exact hf.abs_heat_sub_heat_variance_le' hK ha hc z

/-- **Derivative of Gaussian smoothing along the Mehler curve.** Let `f : V → ℝ` be smooth with
every iterated derivative bounded (`BddSmooth f`), `δ > 0`, `y, v : V` and `0 < θ₀ < 1`. Then
`θ ↦ heat (δ (1 - θ²)) f (y + θ v)` has derivative
`heat (δ (1 - θ₀²)) (∂ᵥ f) (y + θ₀ v) - δ θ₀ · heat (δ (1 - θ₀²)) (Δ f) (y + θ₀ v)` at `θ₀`, where
`∂ᵥ f z = fderiv ℝ f z v`. Source: derived here. -/
lemma BddSmooth.hasDerivAt_heat_mehler {f : V → ℝ} (hf : BddSmooth f) {δ : ℝ} (hδ : 0 < δ)
    (y v : V) {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ < 1) :
    HasDerivAt (fun θ => heat (δ * (1 - θ ^ 2)) f (y + θ • v))
      (heat (δ * (1 - θ₀ ^ 2)) (fun z => fderiv ℝ f z v) (y + θ₀ • v) -
        δ * θ₀ * heat (δ * (1 - θ₀ ^ 2)) (Δ f) (y + θ₀ • v)) θ₀ := by
  rw [hf.laplacian_eq]
  exact hf.hasDerivAt_heat_mehler' hδ y v h0 h1

/-- **First-order variance increment of Gaussian smoothing.** Let `f : V → ℝ` be smooth with every
iterated derivative bounded (`BddSmooth f`), and let `|Δ (Δ f) z| ≤ K` for every `z`. Then for
`0 ≤ c ≤ a` and every `z`, `|heat a f z - heat c f z - (a - c) / 2 · Δ f z| ≤ K / 4 · a (a - c)`.
Source: derived here. -/
lemma BddSmooth.abs_heat_sub_heat_sub_le {f : V → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |Δ (Δ f) z| ≤ K) {a c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (z : V) :
    |heat a f z - heat c f z - (a - c) / 2 * Δ f z| ≤ K / 4 * a * (a - c) := by
  rw [hf.laplacian_eq, (hf.lapB_closed (stdOrthonormalBasis ℝ V)).laplacian_eq] at hK
  rw [hf.laplacian_eq]
  exact hf.abs_heat_sub_heat_sub_le' hK hc hca z

end MathlibLaplacian

section Second

lemma heat_apply_clm {G : V → V →L[ℝ] ℝ} {C : ℝ} (hG : Continuous G) (hb : ∀ z, ‖G z‖ ≤ C)
    (s : ℝ) (x v : V) : heat s G x v = heat s (fun z => G z v) x := by
  rw [heat, ContinuousLinearMap.integral_apply (integrable_heat_integrand hG hb s x)]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma BddSmooth.fderiv2_bound {f : V → ℝ} (hf : BddSmooth f) :
    ∃ C, ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 2
  refine ⟨C, fun z => ?_⟩
  have := hC z
  rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this

/-- **Gaussian average of a smoothed function along a scaled Gaussian.** For continuous
`f : V → E` with `‖f z‖ ≤ C` for every `z`, `s ≥ 0`, `p : V` and `l : ℝ`,
`𝔼 heat s f (p + l W) = heat (l² + s) f p` for a standard Gaussian vector `W`.
Source: derived here. -/
lemma integral_heat_affine {f : V → E} {C : ℝ} (hfc : Continuous f) (hf : ∀ z, ‖f z‖ ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (p : V) (l : ℝ) :
    ∫ w, heat s f (p + l • w) ∂stdGaussian V = heat (l ^ 2 + s) f p := by
  have h := integral_integral_stdGaussian (V := V) (g := fun z => f (p + z)) (by fun_prop)
    (fun z => hf _) l (Real.sqrt s)
  rw [Real.sq_sqrt hs] at h
  unfold heat
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [add_assoc]

end Second

end MathlibExt.Analysis.PDE.GaussianSmoothing
