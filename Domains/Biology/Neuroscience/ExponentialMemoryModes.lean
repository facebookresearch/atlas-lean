/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Plane waves of a neural field with exponential memory

We start with the **differentiated** equation (2.7) of Shamsara et al., on the whole real line.
With constant drives, its drift uses delayed spatial input at the current time minus its
exponentially weighted past, together with a leak. Displacement is measured from the observation
point and lag backwards from the observation time. Integrals use the Bochner convention (zero
for a nonintegrable function); the modal characterization proves integrability. The dispersion
relation and modal exclusions use an even integrable real kernel and positive leak time, memory
rate and propagation speed. The coupling and the real transfer slope may have either sign or
vanish; the source takes positive coupling.

The modal exclusion does not give nonlinear stability, uniform temporal decay, or control of the
full spectrum. It does not transfer to equation (2.1) without its extra integration condition.

Source: E. Shamsara, M. E. Yamakou, F. M. Atay and J. Jost, *Dynamics of neural fields with
exponential temporal kernel* (2024), equations (2.7)–(3.6), (4.1)–(4.5),
<https://doi.org/10.1007/s12064-024-00414-7>.
-/

public section

namespace Domains.Biology.Neuroscience.ExponentialMemoryModes

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- Delayed whole-line input at `(x,t)`, for kernel `J`, propagation speed `ν`, and a real or
complex activity history `h` indexed by position and time. Positive speed samples only the past. -/
@[expose] def current {𝕜 : Type*} [RCLike 𝕜] (J : ℝ → ℝ) (ν : ℝ) (h : ℝ × ℝ → 𝕜) (x t : ℝ) : 𝕜 :=
  ∫ y : ℝ, (J y : 𝕜) * h (x + y, t - |y| / ν)

/-- Unnormalized past of the delayed input: integrate over positive lag and all displacements,
with exponential weight of rate `α`. Positive `α,ν` give a decaying weight and retarded inputs. -/
@[expose] def past {𝕜 : Type*} [RCLike 𝕜] (J : ℝ → ℝ) (α ν : ℝ) (h : ℝ × ℝ → 𝕜) (x t : ℝ) : 𝕜 :=
  ∫ p : ℝ × ℝ, ((Real.exp (-α * p.1) * J p.2 : ℝ) : 𝕜) *
    h (x + p.2, t - p.1 - |p.2| / ν) ∂(volume.restrict (Ioi 0)).prod volume

/-- When the joint lag-displacement integrand is integrable, `past` is the unnormalized
exponential filter of the actual delayed spatial input, evaluated at earlier times. -/
theorem past_eq_filter {𝕜 : Type*} [RCLike 𝕜] (J : ℝ → ℝ) (α ν : ℝ) (h : ℝ × ℝ → 𝕜)
    (x t : ℝ) (hi : Integrable (fun p : ℝ × ℝ ↦ ((Real.exp (-α * p.1) * J p.2 : ℝ) : 𝕜) *
      h (x + p.2, t - p.1 - |p.2| / ν)) ((volume.restrict (Ioi 0)).prod volume)) :
    past J α ν h x t = ∫ u in Ioi 0, (Real.exp (-α * u) : 𝕜) * current J ν h x (t - u) := by
  unfold past
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with u
  simp only [current, ← integral_const_mul, RCLike.ofReal_mul, mul_assoc]

/-- Drift of differentiated equation (2.7), with time constant `τ`, exponential rate `α`,
coupling `c`, speed `ν`, external drive `E`, and internal drive `I₀`. The two drives are constant;
the internal drive occurs in both the current input and its past. -/
@[expose] def field (J F : ℝ → ℝ) (τ α c ν E I₀ : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  E - v (x, t) / τ + α * (c * current J ν (F ∘ v) x t + I₀) -
    α ^ 2 * (c * past J α ν (F ∘ v) x t + (∫ u in Ioi 0, Real.exp (-α * u)) * I₀)

/-- For positive leak time and exponential rate, with constant drives, the uniform constant
histories of the differentiated field with zero drift are exactly those at level `τ * E`. -/
theorem constant_field_eq_zero_iff (J F : ℝ → ℝ) {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (c ν E I₀ v x t : ℝ) : field J F τ α c ν E I₀ (fun _ ↦ v) x t = 0 ↔ v = τ * E := by
  simp only [field, current, past, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    integral_mul_const]
  rw [integral_prod_mul (fun u : ℝ ↦ Real.exp (-α * u)) J]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp [hα.ne', hτ.ne']
  constructor <;> intro h <;> linear_combination -h

/-- The real variational field, or its complexification, with real transfer slope `d`.
It takes a delayed input minus its filtered past and includes the variation of the leak. -/
@[expose] def variation {𝕜 : Type*} [RCLike 𝕜] (J : ℝ → ℝ) (τ α c ν d : ℝ)
    (w : ℝ × ℝ → 𝕜) (x t : ℝ) : 𝕜 :=
  -(w (x, t) / (τ : 𝕜)) + (α * c * d : ℝ) * current J ν w x t -
    (α ^ 2 * c * d : ℝ) * past J α ν w x t

private theorem weighted_deriv {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {W H : A → ℝ} (hW : Integrable W μ) (hH : Measurable H) {M : ℝ}
    (hM : 0 < M) (hb : ∀ᵐ a ∂μ, ‖H a‖ ≤ M) {F : ℝ → ℝ} {v : ℝ}
    (hf : ContDiffAt ℝ 1 F v) :
    HasDerivAt (fun e : ℝ ↦ ∫ a, W a * F (v + e * H a) ∂μ)
      (deriv F v * ∫ a, W a * H a ∂μ) 0 := by
  obtain ⟨K, s, hs, hl⟩ := hf.exists_lipschitzOnWith
  obtain ⟨G, hG, heq⟩ := hl.extend_real
  have hG' : HasDerivAt G (deriv F v) v :=
    (hf.differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq
      (eventually_of_mem hs fun _ hx ↦ (heq hx).symm)
  let B := fun a ↦ ‖W a‖ * (K : ℝ) * ‖H a‖
  have hBi : Integrable B μ := by
    apply ((hW.norm.mul_const (K : ℝ)).mul_const M).mono'
      ((hW.aestronglyMeasurable.norm.mul_const _).mul hH.norm.aestronglyMeasurable)
    filter_upwards [hb] with a ha
    dsimp [B]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := fun (e : ℝ) a ↦ W a * G (v + e * H a)) (F' := fun a ↦ W a * (deriv F v * H a))
    (bound := B) (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun e ↦ hW.aestronglyMeasurable.mul <| (hG.continuous.measurable.comp
      (measurable_const.add (measurable_const.mul hH))).aestronglyMeasurable)
    (by simpa using hW.mul_const (G v))
    (hW.aestronglyMeasurable.mul (measurable_const.mul hH).aestronglyMeasurable) (by
      filter_upwards with a
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro e _ f _
      simp only [Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs]
      have h := hG.norm_sub_le (v + e * H a) (v + f * H a)
      rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul] at h
      dsimp [B]
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ |W a| * (K : ℝ) * |H a| by positivity),
        mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left h (abs_nonneg (W a)))
    hBi (by
      filter_upwards with a
      have h₁ : HasDerivAt (fun e : ℝ ↦ v + e * H a) (H a) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (H a)).const_add v)
      have h₂ : HasDerivAt G (deriv F v) (v + 0 * H a) := by simpa using hG'
      simpa [Function.comp_def] using (h₂.comp 0 h₁).const_mul (W a))
  have hd' : HasDerivAt (fun e : ℝ ↦ ∫ a, W a * G (v + e * H a) ∂μ)
      (deriv F v * ∫ a, W a * H a ∂μ) 0 := by
    convert hd.2 using 1
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun a ↦ by ring)
  apply hd'.congr_of_eventuallyEq
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr hM)] with e he
  apply integral_congr_ae
  filter_upwards [hb] with a ha
  apply congrArg (W a * ·)
  apply heq
  apply hrs
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hM] at he
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg e)).trans_lt he

/-- For an integrable real kernel, at `τ * E` in the differentiated field, a jointly measurable
real perturbation bounded up to the observation time has this directional derivative in amplitude.
Only positive memory rate and speed are needed for this identity. The transfer need only be C¹
near `τ * E`, which is the uniform equilibrium for positive leak time. -/
theorem field_hasDerivAt (J F : ℝ → ℝ) (τ α c ν E I₀ x t : ℝ) (hJ : Integrable J)
    (hα : 0 < α) (hν : 0 < ν) (hf : ContDiffAt ℝ 1 F (τ * E))
    (w : ℝ × ℝ → ℝ) (hw : Measurable w) (hb : ∃ M, ∀ p : ℝ × ℝ, p.2 ≤ t → ‖w p‖ ≤ M) :
    HasDerivAt (fun e : ℝ ↦ field J F τ α c ν E I₀ (fun p ↦ τ * E + e * w p) x t)
      (variation J τ α c ν (deriv F (τ * E)) w x t) 0 := by
  obtain ⟨M, hM⟩ := hb
  have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let now := fun y : ℝ ↦ (x + y, t - |y| / ν)
  let thenAt := fun p : ℝ × ℝ ↦ (x + p.2, t - p.1 - |p.2| / ν)
  have hc := weighted_deriv hJ (hw.comp (show Measurable now by dsimp [now]; fun_prop)) hpos
    (Eventually.of_forall fun y ↦ (hM (now y)
      (sub_le_self _ (div_nonneg (abs_nonneg _) hν.le))).trans (le_max_left ..)) hf
  have hμ : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod volume, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hp := weighted_deriv ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_prod hJ)
    (hw.comp (show Measurable thenAt by dsimp [thenAt]; fun_prop)) hpos
    (hμ.mono fun p hu ↦ (hM (thenAt p)
      ((sub_le_self _ (div_nonneg (abs_nonneg _) hν.le)).trans (sub_le_self _ hu.le))).trans
        (le_max_left ..)) hf
  have hl := (hasDerivAt_const (0 : ℝ) E).sub
    ((((hasDerivAt_id (0 : ℝ)).mul_const (w (x, t))).const_add (τ * E)).div_const τ)
  have h := (hl.add (((hc.const_mul c).add_const I₀).const_mul α)).sub
    (((hp.const_mul c).add_const ((∫ u in Ioi 0, Real.exp (-α * u)) * I₀)).const_mul (α ^ 2))
  convert h using 1
  · rfl
  simp only [variation, current, past, RCLike.ofReal_real_eq_id, id_eq, Function.comp_def,
    now, thenAt, one_mul, zero_sub]
  ring

/-- With real kernel, parameters and history, embedding the real variational field in `ℂ` gives
exactly the complex variational field of the embedded history. -/
theorem variation_ofReal (J : ℝ → ℝ) (τ α c ν d : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    variation J τ α c ν d (fun p ↦ (w p : ℂ)) x t = (variation J τ α c ν d w x t : ℝ) := by
  have cast (r : ℝ) : (RCLike.ofReal r : ℂ) = Complex.ofReal r := rfl
  simp only [variation, current, past, RCLike.ofReal_real_eq_id, id_eq, cast, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    ← integral_complex_ofReal]

private theorem variation_map (L : ℂ →L[ℝ] ℝ) (J : ℝ → ℝ) (τ α c ν d : ℝ)
    (w : ℝ × ℝ → ℂ) (x t : ℝ)
    (hc : Integrable (fun y : ℝ ↦ (J y : ℂ) * w (x + y, t - |y| / ν)))
    (hp : Integrable (fun p : ℝ × ℝ ↦ ((Real.exp (-α * p.1) * J p.2 : ℝ) : ℂ) *
      w (x + p.2, t - p.1 - |p.2| / ν)) ((volume.restrict (Ioi 0)).prod volume)) :
    L (variation J τ α c ν d w x t) = variation J τ α c ν d (L ∘ w) x t := by
  have cast (r : ℝ) : (RCLike.ofReal r : ℂ) = Complex.ofReal r := rfl
  have mul (r : ℝ) (b : ℂ) : L ((r : ℂ) * b) = r * L b := by
    rw [← Complex.real_smul, L.map_smul]
    rfl
  have div (r : ℝ) (b : ℂ) : L (b / (r : ℂ)) = L b / r := by
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, mul, div_eq_inv_mul]
  simp only [variation, current, past, cast, map_sub, map_add, map_neg, mul, div,
    ← L.integral_comp_comm hc, ← L.integral_comp_comm hp, RCLike.ofReal_real_eq_id, id_eq,
    Function.comp_apply]

/-- For a complex history whose delayed inputs are integrable, the complex variational field's
real and imaginary parts are exactly the real variational fields of the two component histories.
Only the real transfer slope enters; no holomorphic extension of the nonlinearity is used. -/
theorem variation_parts (J : ℝ → ℝ) (τ α c ν d : ℝ) (w : ℝ × ℝ → ℂ) (x t : ℝ)
    (hc : Integrable (fun y : ℝ ↦ (J y : ℂ) * w (x + y, t - |y| / ν)))
    (hp : Integrable (fun p : ℝ × ℝ ↦ ((Real.exp (-α * p.1) * J p.2 : ℝ) : ℂ) *
      w (x + p.2, t - p.1 - |p.2| / ν)) ((volume.restrict (Ioi 0)).prod volume)) :
    (variation J τ α c ν d w x t).re = variation J τ α c ν d (fun p ↦ (w p).re) x t ∧
    (variation J τ α c ν d w x t).im = variation J τ α c ν d (fun p ↦ (w p).im) x t :=
  ⟨variation_map Complex.reCLM J τ α c ν d w x t hc hp,
    variation_map Complex.imCLM J τ α c ν d w x t hc hp⟩

/-- Plane wave with real spatial wave number `k` and complex temporal exponent `z`;
`p.1` is position and `p.2` time. -/
@[expose] def wave (z : ℂ) (k : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (z * p.2 + Complex.I * k * p.1)

/-- Fourier–Laplace spatial multiplier with the negative Fourier sign. Its integral converges
absolutely for integrable real `J`, positive propagation speed and `0 ≤ z.re`. -/
@[expose] def symbol (J : ℝ → ℝ) (ν : ℝ) (z : ℂ) (k : ℝ) : ℂ :=
  ∫ y : ℝ, (J y : ℂ) * Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * k * y)

/-- The lag transform converges absolutely and has value `1 / (α + z)` whenever
`α + z.re > 0`. Nonvanishing of the denominator alone does not ensure convergence. -/
private theorem lag_transform {α : ℝ} {z : ℂ} (h : 0 < α + z.re) :
    IntegrableOn (fun u : ℝ ↦ Complex.exp (-((α : ℂ) + z) * u)) (Ioi 0) ∧
      (∫ u : ℝ in Ioi 0, Complex.exp (-((α : ℂ) + z) * u)) = 1 / (α + z) := by
  have hn : (-((α : ℂ) + z)).re < 0 := by
    simpa only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, neg_lt_zero] using h
  refine ⟨integrableOn_exp_mul_complex_Ioi hn 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hn]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]

/-- Reflection in the whole-line integral reverses the Fourier sign when the real spatial
kernel is even. It does not amount to conjugating the generally complex lag factor. -/
theorem symbol_neg (J : ℝ → ℝ) (he : Function.Even J) (ν : ℝ) (z : ℂ) (k : ℝ) :
    symbol J ν z (-k) = symbol J ν z k := by
  unfold symbol
  rw [← integral_neg_eq_self (fun y : ℝ ↦ (J y : ℂ) *
    Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * k * y)) volume]
  apply integral_congr_ae
  filter_upwards with y
  rw [he y]
  simp

private theorem phase_bound {z : ℂ} (hz : 0 ≤ z.re) {ν : ℝ} (hν : 0 < ν) (k y : ℝ) :
    ‖Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * k * y)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.neg_re, Complex.I_re, zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (div_nonneg (abs_nonneg _) hν.le)

/-- For an integrable real kernel, positive speed and a temporal exponent with nonnegative real
part, the spatial transform is absolutely convergent and its modulus is at most the kernel's
absolute integral, at every real wave number. -/
theorem symbol_bound {J : ℝ → ℝ} (hJ : Integrable J) {ν : ℝ} (hν : 0 < ν) {z : ℂ}
    (hz : 0 ≤ z.re) (k : ℝ) :
    Integrable (fun y : ℝ ↦ (J y : ℂ) * Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * k * y)) ∧
      ‖symbol J ν z k‖ ≤ ∫ y, |J y| := by
  have h (y : ℝ) : ‖(J y : ℂ) * Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * k * y)‖ ≤
      |J y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (phase_bound hz hν k y)
  have hm : Continuous (fun y : ℝ ↦ Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * k * y)) := by
    fun_prop
  refine ⟨hJ.norm.mono' (hJ.ofReal.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Eventually.of_forall h), (norm_integral_le_integral_norm _).trans ?_⟩
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hJ.norm
  exact Eventually.of_forall h

private theorem wave_shift (z : ℂ) (k ν x t u y : ℝ) :
    wave z k (x + y, t - u - |y| / ν) = wave z k (x, t) * Complex.exp (-z * u) *
      Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * (-k : ℝ) * y) := by
  unfold wave
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The current integrand of a plane wave at displacement `y` is the wave at `(x, t)` times the
integrand of `symbol` at wave number `-k`. -/
private theorem wave_current_integrand (J : ℝ → ℝ) (z : ℂ) (k ν x t y : ℝ) :
    (J y : ℂ) * wave z k (x + y, t - |y| / ν) = wave z k (x, t) *
      ((J y : ℂ) * Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * (-k : ℝ) * y)) := by
  have h := wave_shift z k ν x t 0 y
  simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h]
  ring

private theorem current_wave (J : ℝ → ℝ) (he : Function.Even J) (ν : ℝ) (z : ℂ) (k x t : ℝ) :
    current J ν (wave z k) x t = wave z k (x, t) * symbol J ν z k := by
  rw [← symbol_neg J he, symbol, current, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ wave_current_integrand J z k ν x t y)

/-- The past integrand of a plane wave at lag `u` and displacement `y` is the wave at `(x, t)`
times the lag factor `exp (-(α + z) u)` and the integrand of `symbol` at wave number `-k`. -/
private theorem wave_past_integrand (J : ℝ → ℝ) (α : ℝ) (z : ℂ) (k ν x t u y : ℝ) :
    ((Real.exp (-α * u) * J y : ℝ) : ℂ) * wave z k (x + y, t - u - |y| / ν) =
      wave z k (x, t) * (Complex.exp (-((α : ℂ) + z) * u) *
        ((J y : ℂ) * Complex.exp (-z * (|y| / ν : ℝ) - Complex.I * (-k : ℝ) * y))) := by
  have hLag : -((α : ℂ) + z) * u = ((-α * u : ℝ) : ℂ) + -z * u := by
    push_cast
    ring
  rw [wave_shift, Complex.ofReal_mul, Complex.ofReal_exp, hLag, Complex.exp_add]
  ring

private theorem past_wave (J : ℝ → ℝ) (he : Function.Even J) (ν α : ℝ) (z : ℂ)
    (h : 0 < α + z.re) (k x t : ℝ) : past J α ν (wave z k) x t =
      wave z k (x, t) * ((1 / ((α : ℂ) + z)) * symbol J ν z k) := by
  rw [← symbol_neg J he, symbol, ← (lag_transform h).2, ← integral_prod_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    wave_past_integrand J α z k ν x t p.1 p.2)

/-- A mode has absolutely integrable delayed inputs, and its time derivative is the
complexified variational field at every point. No dispersion relation is assumed. -/
@[expose] def IsMode (J : ℝ → ℝ) (τ α c ν d : ℝ) (z : ℂ) (k : ℝ) : Prop :=
  ∀ x t : ℝ, (Integrable (fun y : ℝ ↦ (J y : ℂ) * wave z k (x + y, t - |y| / ν)) ∧
    Integrable (fun p : ℝ × ℝ ↦ ((Real.exp (-α * p.1) * J p.2 : ℝ) : ℂ) *
      wave z k (x + p.2, t - p.1 - |p.2| / ν)) ((volume.restrict (Ioi 0)).prod volume)) ∧
    HasDerivAt (fun s : ℝ ↦ wave z k (x, s)) (variation J τ α c ν d (wave z k) x t) t

private theorem wave_deriv (z : ℂ) (k x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ wave z k (x, s)) (wave z k (x, t) * z) t := by
  simpa [wave] using (((((hasDerivAt_id t).ofReal_comp).const_mul z).add_const
    (Complex.I * k * x)).cexp)

/-- A plane wave of nonnegative real growth has absolutely integrable current and past inputs
for integrable real `J` on the line and positive memory rate and propagation speed. -/
theorem wave_inputs_integrable {J : ℝ → ℝ} (hJ : Integrable J) {α ν : ℝ} (hα : 0 < α)
    (hν : 0 < ν) {z : ℂ} (hz : 0 ≤ z.re) (k x t : ℝ) :
    Integrable (fun y : ℝ ↦ (J y : ℂ) * wave z k (x + y, t - |y| / ν)) ∧
      Integrable (fun p : ℝ × ℝ ↦ ((Real.exp (-α * p.1) * J p.2 : ℝ) : ℂ) *
        wave z k (x + p.2, t - p.1 - |p.2| / ν)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hs := (symbol_bound hJ hν hz (-k)).1
  have ht := (lag_transform (α := α) (z := z) (by linarith)).1
  constructor
  · exact (hs.const_mul (wave z k (x, t))).congr (Eventually.of_forall fun y ↦
      (wave_current_integrand J z k ν x t y).symm)
  · exact ((ht.mul_prod hs).const_mul (wave z k (x, t))).congr (Eventually.of_forall fun p ↦
      (wave_past_integrand J α z k ν x t p.1 p.2).symm)

private theorem wave_past_bound {z : ℂ} (hz : 0 ≤ z.re) (k t : ℝ) (p : ℝ × ℝ) (ht : p.2 ≤ t) :
    ‖wave z k p‖ ≤ Real.exp (z.re * t) := by
  simp only [wave, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, zero_mul, add_zero, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left ht hz

/-- For integrable real connectivity, positive memory rate and speed, and a transfer C¹ near
`τ * E`, the real and imaginary parts of any plane wave with `0 ≤ z.re` are admissible real
history directions. Their amplitude derivatives in the differentiated nonlinear field are the
respective components of its complex variational field. No complex transfer is required. -/
theorem field_wave_derivatives {J : ℝ → ℝ} (hJ : Integrable J) (F : ℝ → ℝ) (τ α c ν E I₀ : ℝ)
    (hα : 0 < α) (hν : 0 < ν) (hf : ContDiffAt ℝ 1 F (τ * E)) (z : ℂ) (hz : 0 ≤ z.re)
    (k x t : ℝ) :
    HasDerivAt (fun e : ℝ ↦ field J F τ α c ν E I₀ (fun p ↦ τ * E + e * (wave z k p).re) x t)
      (variation J τ α c ν (deriv F (τ * E)) (wave z k) x t).re 0 ∧
    HasDerivAt (fun e : ℝ ↦ field J F τ α c ν E I₀ (fun p ↦ τ * E + e * (wave z k p).im) x t)
      (variation J τ α c ν (deriv F (τ * E)) (wave z k) x t).im 0 := by
  have hi := wave_inputs_integrable hJ hα hν hz k x t
  have parts := variation_parts J τ α c ν (deriv F (τ * E)) (wave z k) x t hi.1 hi.2
  rw [parts.1, parts.2]
  have hw : Continuous (wave z k) := by unfold wave; fun_prop
  constructor
  · apply field_hasDerivAt _ _ _ _ _ _ _ _ _ _ hJ hα hν hf _
      (Complex.continuous_re.comp hw).measurable
    exact ⟨_, fun p ht ↦ (Complex.abs_re_le_norm _).trans (wave_past_bound hz k t p ht)⟩
  · apply field_hasDerivAt _ _ _ _ _ _ _ _ _ _ hJ hα hν hf _
      (Complex.continuous_im.comp hw).measurable
    exact ⟨_, fun p ht ↦ (Complex.abs_im_le_norm _).trans (wave_past_bound hz k t p ht)⟩

/-- For an even integrable real kernel on the line, positive leak time, memory rate and speed,
a plane wave of nonnegative real growth solves the complexified variational equation iff it
satisfies the dispersion relation. Here `d` is the real transfer slope; the gain is `α*c*τ*d`,
with `d = deriv F (τ * E)` for the first variation at the uniform equilibrium. The temporal
integral converges absolutely because `α + z.re > 0`; a nonzero denominator alone is not enough. -/
theorem mode_iff {J : ℝ → ℝ} (hJ : Integrable J) (he : Function.Even J) {τ α ν : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hν : 0 < ν) (c d : ℝ) (z : ℂ) (hz : 0 ≤ z.re) (k : ℝ) :
    IsMode J τ α c ν d z k ↔
      1 + τ * z = (α * c * τ * d : ℝ) * z / (α + z) * symbol J ν z k := by
  have ha : 0 < α + z.re := add_pos_of_pos_of_nonneg hα hz
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have ha' : (α : ℂ) + z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  have cast (r : ℝ) : (RCLike.ofReal r : ℂ) = Complex.ofReal r := rfl
  have atPoint (x t : ℝ) : variation J τ α c ν d (wave z k) x t = wave z k (x, t) *
      (-(1 / τ : ℂ) + (α * c * d : ℝ) * symbol J ν z k -
        (α ^ 2 * c * d : ℝ) * (1 / ((α : ℂ) + z)) * symbol J ν z k) := by
    rw [variation, current_wave J he, past_wave J he ν α z ha]
    simp only [cast]
    ring
  have alg : z = -(1 / τ : ℂ) + (α * c * d : ℝ) * symbol J ν z k -
      (α ^ 2 * c * d : ℝ) * (1 / ((α : ℂ) + z)) * symbol J ν z k ↔
      1 + τ * z = (α * c * τ * d : ℝ) * z / (α + z) * symbol J ν z k := by
    push_cast
    field_simp [hτ', ha']
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro hm
    apply alg.mp
    have h := (wave_deriv z k 0 0).unique (hm 0 0).2
    rw [atPoint] at h
    simpa [wave] using h
  · intro h x t
    refine ⟨wave_inputs_integrable hJ hα hν hz k x t, ?_⟩
    rw [atPoint, ← alg.mpr h]
    exact wave_deriv z k x t

/-- At positive leak time, memory rate and speed, no real wave number gives a static mode of the
variational field for an even integrable real kernel, regardless of the coupling or slope. -/
theorem no_static_mode {J : ℝ → ℝ} (hJ : Integrable J) (he : Function.Even J) {τ α ν : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hν : 0 < ν) (c d k : ℝ) : ¬ IsMode J τ α c ν d 0 k := by
  rw [mode_iff hJ he hτ hα hν c d 0 (by simp)]
  simp

private theorem ratio_lt_one {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖z‖ / ‖(α : ℂ) + z‖ < 1 := by
  have hs : ‖z‖ ^ 2 < ‖(α : ℂ) + z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, zero_add]
    nlinarith [mul_nonneg hα.le hz, sq_pos_of_pos hα]
  have hn : ‖z‖ < ‖(α : ℂ) + z‖ := by nlinarith [norm_nonneg z, norm_nonneg ((α : ℂ) + z)]
  exact (div_lt_one ((norm_nonneg z).trans_lt hn)).mpr hn

/-- In the differentiated whole-line field, an even integrable real kernel, positive leak time,
memory rate and propagation speed, and `|α*c*τ*d| * ∫ |J| ≤ 1` exclude **every** plane-wave
mode with nonnegative real growth, including purely imaginary exponents. The slope `d` is
`deriv F (τ * E)` for a transfer continuously differentiable near the uniform equilibrium.
This includes zero gain and the unit endpoint; it is not nonlinear asymptotic stability or a
statement about the full spectrum. -/
theorem no_mode_of_gain_le_one {J : ℝ → ℝ} (hJ : Integrable J) (he : Function.Even J)
    {τ α ν : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hν : 0 < ν) (c d : ℝ)
    (hg : |α * c * τ * d| * (∫ y, |J y|) ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) (k : ℝ) :
    ¬ IsMode J τ α c ν d z k := by
  intro hm
  have h := congrArg norm ((mode_iff hJ he hτ hα hν c d z hz k).mp hm)
  have hl : 1 ≤ ‖1 + (τ : ℂ) * z‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [Complex.mul_re, mul_nonneg hτ.le hz]
  have hratio := ratio_lt_one hα hz
  have hS := (symbol_bound hJ hν hz k).2
  rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hD : |α * c * τ * d| * ‖symbol J ν z k‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hS (abs_nonneg _)).trans hg
  have hl' : ‖1 + (τ : ℂ) * z‖ ≤ ‖z‖ / ‖(α : ℂ) + z‖ := by
    rw [h]
    calc
      _ = (|α * c * τ * d| * ‖symbol J ν z k‖) * (‖z‖ / ‖(α : ℂ) + z‖) := by ring
      _ ≤ _ := mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (norm_nonneg _)) hD
  exact (not_lt_of_ge (hl.trans hl')) hratio

end

end Domains.Biology.Neuroscience.ExponentialMemoryModes
