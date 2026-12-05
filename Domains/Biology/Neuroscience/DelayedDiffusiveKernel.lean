/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Delayed input for a diffusive neural field

On `[-1,1]`, a signal travels from `y` to `x` in time `τ₀ + |x-y|`. A continuous real firing
law differentiable at zero gives a first variation on continuous histories in the uniform norm.
The source uses `S(0) = 0` to model a zero resting state, positive leak and diffusion in its
diffusive regime, and nonzero connectivity amplitude. The derivative at zero need not be taken
at an equilibrium. The calculations below allow arbitrary real leak, diffusion and amplitude.
A single exponential kernel gives explicit boundary corrections on nonresonant exponential-time
modes with even or odd hyperbolic spatial profiles. These evaluations neither impose the Neumann
conditions nor assert that a profile is an eigenfunction.

Source: L. Spek, Y. A. Kuznetsov and S. A. van Gils, *Neural field models with transmission
delays and diffusion* (2020), Eq. (4), Lemma 32 and Eqs. (49), (54), (56)–(57),
<https://doi.org/10.1186/s13408-020-00098-5>.
-/

namespace Domains.Biology.Neuroscience.DelayedDiffusiveKernel

open MeasureTheory Set Topology

public section
noncomputable section

/-- The spatial interval of the neural field, including both no-flux endpoints. -/
abbrev Site := Icc (-1 : ℝ) 1

/-- A jointly continuous history on the closed time-space rectangle. For the real and complex
histories used below, the continuous-map norm is the uniform norm on this compact rectangle. -/
abbrev History (h : ℝ) (K : Type*) [TopologicalSpace K] := C(Icc (-h) 0 × Site, K)

/-- Parameters of one exponential kernel, with decay `μ > 0`, nonnegative propagation offset
and `h ≥ offset + 2`. Transmission speed is one. The formulas accept real `α`, `d` and `η`
without the positive leak and diffusion or the nonzero amplitude of the diffusive example. -/
structure Field where
  h : ℝ
  offset : ℝ
  α : ℝ
  d : ℝ
  μ : ℝ
  η : ℝ
  offset_nonneg : 0 ≤ offset
  horizon : offset + 2 ≤ h
  decay_pos : 0 < μ

/-- Past time sampled between two sites. A nonnegative offset and a horizon of at least
`offset + 2` put this point in the closed history interval, even at opposite endpoints. -/
@[expose] def sampleTime (p : Field) (x y : Site) : Icc (-p.h) 0 :=
  ⟨-p.offset - |(x : ℝ) - y|, by
    have hd : |(x : ℝ) - y| ≤ 2 := abs_le.mpr ⟨by linarith [x.2.1, y.2.2],
      by linarith [x.2.2, y.2.1]⟩
    exact ⟨by linarith [p.horizon], by linarith [p.offset_nonneg, abs_nonneg ((x : ℝ) - y)]⟩⟩

private abbrev clamp (y : ℝ) : Site := projIcc (-1) 1 (by norm_num) y

private def weighted {K : Type*} [RCLike K] (p : Field) (φ : History p.h K) :
    C(ℝ × Site, K) where
  toFun v := ((p.α * p.η * Real.exp (-p.μ * |(v.2 : ℝ) - clamp v.1|) : ℝ) : K) *
    φ (sampleTime p v.2 (clamp v.1), clamp v.1)
  continuous_toFun := by unfold sampleTime; fun_prop

private noncomputable def integrateSamples {K : Type*} [RCLike K] (p : Field)
    (φ : History p.h K) : C(Site, K) := ∫ y in (-1 : ℝ)..1, (weighted p φ).curry y

private theorem integrateSamples_apply {K : Type*} [RCLike K] (p : Field)
    (φ : History p.h K) (x : Site) : integrateSamples p φ x =
      ∫ y in (-1 : ℝ)..1, weighted p φ (y, x) :=
  ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
    ((weighted p φ).curry.continuous.intervalIntegrable _ _)).symm

private theorem weighted_int {K : Type*} [RCLike K] (p : Field) (φ : History p.h K) (x : Site) :
    IntervalIntegrable (fun y => weighted p φ (y, x)) volume (-1) 1 :=
  ((weighted p φ).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

private theorem samples_bound {K : Type*} [RCLike K] (p : Field) (φ : History p.h K) :
    ‖integrateSamples p φ‖ ≤ (2 * |p.α * p.η|) * ‖φ‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  rw [integrateSamples_apply]
  have hb (y : ℝ) : ‖weighted p φ (y, x)‖ ≤ |p.α * p.η| * ‖φ‖ := by
    change ‖((_ : ℝ) : K) * φ _‖ ≤ _
    rw [norm_mul, RCLike.norm_ofReal, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul _ (φ.norm_coe_le_norm _) (norm_nonneg _) (abs_nonneg _)
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.decay_pos.le) (abs_nonneg _)))
  calc
    _ ≤ (|p.α * p.η| * ‖φ‖) * |(1 : ℝ) - -1| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => hb y)
    _ = _ := by norm_num; ring

private def samplesCLM (K : Type*) [RCLike K] (p : Field) : History p.h K →L[K] C(Site, K) :=
  LinearMap.mkContinuous
    { toFun := integrateSamples p
      map_add' := by
        intro f g
        ext x
        simp only [ContinuousMap.add_apply, integrateSamples_apply]
        rw [← intervalIntegral.integral_add (weighted_int p f x) (weighted_int p g x)]
        exact intervalIntegral.integral_congr fun _ _ => mul_add ..
      map_smul' := by
        intro a f
        ext x
        simp only [ContinuousMap.smul_apply, integrateSamples_apply, RingHom.id_apply, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => mul_left_comm .. }
    _ (samples_bound p)

/-- The actual nonlinear input for a continuous real firing law `S`. Continuity, not just a
scalar derivative at zero, ensures that every continuous history gives a continuous field. -/
def input (p : Field) (S : ℝ → ℝ) (hS : Continuous S) (φ : History p.h ℝ) : C(Site, ℝ) :=
  integrateSamples p ((⟨S, hS⟩ : C(ℝ, ℝ)).comp φ)

/-- For real parameters with `μ > 0`, `τ₀ = offset ≥ 0` and `h ≥ τ₀ + 2`, let `S : ℝ → ℝ` be
continuous and `φ` a continuous history on `[-h,0] × [-1,1]`. At every `x ∈ [-1,1]` the input is
$\alpha\int_{-1}^{1}\eta e^{-\mu|x-y|}S(\varphi(-\tau_0-|x-y|,y))\,dy$.
Here `α` and `η` are arbitrary real numbers; `IccExtend` only extends the integrand outside the
integration interval. -/
theorem input_apply (p : Field) (S : ℝ → ℝ) (hS : Continuous S) (φ : History p.h ℝ)
    (x : Site) : input p S hS φ x = p.α * ∫ y in (-1 : ℝ)..1,
      IccExtend (by norm_num) (fun y : Site =>
      p.η * Real.exp (-p.μ * |(x : ℝ) - y|) * S (φ (sampleTime p x y, y))) y := by
  rw [input, integrateSamples_apply, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  change p.α * p.η * _ * S (φ _) = p.α * (p.η * _ * S (φ _))
  simp only [mul_assoc]

/-- The bounded linear delayed input with real slope `s`, over either the real history space or
its complexification. Only the slope, never the nonlinear firing law, is extended to scalars. -/
def variation (K : Type*) [RCLike K] (p : Field) (s : ℝ) : History p.h K →L[K] C(Site, K) :=
  (samplesCLM K p).comp ((s : K) • ContinuousLinearMap.id K _)

/-- At every site, the bounded linear variation integrates the delayed sample against the same
real kernel as the nonlinear input, with coefficient `α s`. Valid for real and complex histories. -/
theorem variation_apply {K : Type*} [RCLike K] (p : Field) (s : ℝ) (φ : History p.h K)
    (x : Site) : variation K p s φ x = ((p.α * s : ℝ) : K) * ∫ y in (-1 : ℝ)..1,
      IccExtend (by norm_num) (fun y : Site => ((p.η * Real.exp (-p.μ * |(x : ℝ) - y|) : ℝ) : K) *
        φ (sampleTime p x y, y)) y := by
  change integrateSamples p ((s : K) • φ) x = _
  rw [integrateSamples_apply, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  change ((_ : ℝ) : K) * ((s : K) * φ _) = ((_ : ℝ) : K) * (((_ : ℝ) : K) * φ _)
  push_cast
  ring

private theorem firingLift_hasFDerivAt {h s : ℝ} {S : ℝ → ℝ} (hS : Continuous S)
    (hs : HasDerivAt S s 0) :
    HasFDerivAt (fun φ : History h ℝ => (⟨S, hS⟩ : C(ℝ, ℝ)).comp φ)
      (s • ContinuousLinearMap.id ℝ _) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp hs.isLittleO he)
  apply Metric.eventually_nhds_iff_ball.mpr
  refine ⟨δ, hδ, fun φ hφ => (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hφ
  have ht := hb (φ t) (by simpa only [Metric.mem_ball, dist_zero_right] using
    (φ.norm_coe_le_norm t).trans_lt hφ)
  have ht' : ‖S (φ t) - S 0 - s * φ t‖ ≤ ε * ‖φ t‖ := by
    simpa [mul_comm s] using ht
  simpa using ht'.trans (mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm t) he.le)

/-- For a continuous real firing law with derivative `s` at zero, the delayed input has
Fréchet derivative `variation ℝ p s` at the zero history in the uniform norm. The remainder
subtracts the actual input there; neither `S 0 = 0` nor a zero equilibrium is required. -/
theorem input_hasFDerivAt (p : Field) {S : ℝ → ℝ} (hS : Continuous S)
    {s : ℝ} (hs : HasDerivAt S s 0) : HasFDerivAt (input p S hS) (variation ℝ p s) 0 :=
  (samplesCLM ℝ p).hasFDerivAt.comp 0 (firingLift_hasFDerivAt hS hs)

/-- On real histories the complex-linear variation is the complex embedding of the real
variation with the same slope. By complex linearity this determines its action on `u + i v`;
no complex extension of the continuous real firing law is involved. -/
theorem variation_ofReal (p : Field) (s : ℝ) (φ : History p.h ℝ) (x : Site) :
    variation ℂ p s ((⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp φ) x =
      (variation ℝ p s φ x : ℂ) := by
  change integrateSamples p ((s : ℂ) • _) x = (integrateSamples p (s • φ) x : ℂ)
  rw [integrateSamples_apply, integrateSamples_apply]
  change _ = Complex.ofRealCLM (∫ y in (-1 : ℝ)..1, weighted p (s • φ) (y, x))
  rw [← Complex.ofRealCLM.intervalIntegral_comp_comm (weighted_int p _ x)]
  apply intervalIntegral.integral_congr
  intro y _
  change ((_ : ℝ) : ℂ) * ((s : ℂ) * (φ _ : ℂ)) = ((_ * (s * φ _) : ℝ) : ℂ)
  push_cast
  rfl

/-- A complex history with temporal factor `exp(z θ)` and continuous spatial profile `q`. -/
@[expose] def modeHistory (p : Field) (z : ℂ) (q : ℝ → ℂ) (hq : Continuous q) : History p.h ℂ :=
  ⟨fun t => Complex.exp (z * (t.1 : ℝ)) * q (t.2 : ℝ), by fun_prop⟩

/-- Substituting a continuous spatial profile times `exp(z θ)` into the complexified first
variation gives the shifted decay `μ + z` and the offset factor `exp(−τ₀ z)` at every site. -/
theorem variation_mode (p : Field) (s : ℝ) (z : ℂ) (q : ℝ → ℂ) (hq : Continuous q) (x : Site) :
    variation ℂ p s (modeHistory p z q hq) x =
      ((p.α * s * p.η : ℝ) : ℂ) * Complex.exp (-p.offset * z) *
        ∫ y in (-1 : ℝ)..1, Complex.exp (-(p.μ + z) * (|(x : ℝ) - y| : ℝ)) * q y := by
  rw [variation_apply, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by norm_num)] at hy
  simp only [IccExtend, Function.comp_apply, projIcc_of_mem _ hy, modeHistory,
    ContinuousMap.coe_mk, sampleTime]
  push_cast
  change (p.α : ℂ) * s * ((p.η : ℂ) * (Real.exp (-p.μ * |(x : ℝ) - y|) : ℂ) *
    (Complex.exp (z * (-↑p.offset - ↑|(x : ℝ) - y|)) * q y)) = _
  rw [Complex.ofReal_exp]
  push_cast
  have e : Complex.exp (-(p.μ : ℂ) * ↑|(x : ℝ) - y|) *
      Complex.exp (z * (-↑p.offset - ↑|(x : ℝ) - y|)) =
      Complex.exp (-↑p.offset * z) * Complex.exp (-(↑p.μ + z) * ↑|(x : ℝ) - y|) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination (p.α : ℂ) * s * p.η * q y * e

open Complex (exp cosh sinh)

private def expIntegrand (k ρ : ℂ) (x y : ℝ) : ℂ := exp (-k * ↑|x - y|) * exp (ρ * y)

private theorem expIntegral (k ρ : ℂ) (hn : k ^ 2 ≠ ρ ^ 2) (x : Site) :
    (k ^ 2 - ρ ^ 2) * (∫ y in (-1 : ℝ)..1, expIntegrand k ρ x y) =
      2 * k * exp (ρ * (x : ℝ)) - (k - ρ) * exp (-k) * exp (-(k * (x : ℝ))) * exp (-ρ) -
        (k + ρ) * exp (-k) * exp (k * (x : ℝ)) * exp ρ := by
  have h₁ : k + ρ ≠ 0 := fun h => hn (by linear_combination (k - ρ) * h)
  have h₂ : ρ - k ≠ 0 := fun h => hn (by linear_combination -(k + ρ) * h)
  have hc : Continuous (expIntegrand k ρ x) := by unfold expIntegrand; fun_prop
  have left : (∫ y in (-1 : ℝ)..(x : ℝ), expIntegrand k ρ x y) =
      exp (-(k * (x : ℝ))) * ∫ y in (-1 : ℝ)..(x : ℝ), exp ((k + ρ) * y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le x.2.1] at hy
    simp only [expIntegrand, abs_of_nonneg (sub_nonneg.mpr hy.2), Complex.ofReal_sub,
      ← Complex.exp_add]
    congr 1
    ring
  have right : (∫ y in (x : ℝ)..1, expIntegrand k ρ x y) =
      exp (k * (x : ℝ)) * ∫ y in (x : ℝ)..1, exp ((ρ - k) * y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le x.2.2] at hy
    simp only [expIntegrand, abs_of_nonpos (sub_nonpos.mpr hy.1), Complex.ofReal_neg,
      Complex.ofReal_sub, ← Complex.exp_add]
    congr 1
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) (x : ℝ))
    (hc.intervalIntegrable (x : ℝ) 1), left, right, integral_exp_mul_complex h₁,
    integral_exp_mul_complex h₂]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_add_rev, sub_mul,
    add_mul, Complex.exp_sub, Complex.exp_add, Complex.exp_neg]
  field_simp
  ring

private theorem hyperbolicIntegral (odd : Bool) (k ρ : ℂ) (hn : k ^ 2 ≠ ρ ^ 2) (x : Site) :
    (∫ y in (-1 : ℝ)..1, exp (-k * ↑|(x : ℝ) - y|) *
      (if odd then sinh else cosh) (ρ * y)) =
      2 * (k * (if odd then sinh else cosh) (ρ * (x : ℝ)) -
        exp (-k) * (if odd then sinh else cosh) (k * (x : ℝ)) *
          (if odd then ρ * cosh ρ + k * sinh ρ else k * cosh ρ + ρ * sinh ρ)) /
        (k ^ 2 - ρ ^ 2) := by
  have hc (r : ℂ) : IntervalIntegrable (expIntegrand k r x) volume (-1) 1 :=
    (by unfold expIntegrand; fun_prop : Continuous (expIntegrand k r x)).intervalIntegrable _ _
  have hp := expIntegral k ρ hn x
  have hm := expIntegral k (-ρ) (by simpa using hn) x
  simp only [neg_sq, neg_mul, neg_neg, sub_neg_eq_add] at hm
  apply (eq_div_iff (sub_ne_zero.mpr hn)).2
  cases odd
  · change (∫ y in (-1 : ℝ)..1, _ * ((exp _ + exp _) / 2)) * _ = _
    have he (y : ℝ) : exp (-k * ↑|(x : ℝ) - y|) * ((exp (ρ * y) + exp (-(ρ * y))) / 2) =
        (expIntegrand k ρ x y + expIntegrand k (-ρ) x y) / 2 := by
      simp only [expIntegrand, neg_mul]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hc ρ) (hc (-ρ))]
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.cosh, Complex.sinh, neg_mul] at *
    linear_combination hp / 2 + hm / 2
  · change (∫ y in (-1 : ℝ)..1, _ * ((exp _ - exp _) / 2)) * _ = _
    have he (y : ℝ) : exp (-k * ↑|(x : ℝ) - y|) * ((exp (ρ * y) - exp (-(ρ * y))) / 2) =
        (expIntegrand k ρ x y - expIntegrand k (-ρ) x y) / 2 := by
      simp only [expIntegrand, neg_mul]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hc ρ) (hc (-ρ))]
    simp only [↓reduceIte, Complex.cosh, Complex.sinh, neg_mul] at *
    linear_combination hp / 2 - hm / 2

/-- Take `μ > 0`, `τ₀ = offset ≥ 0`, `h ≥ τ₀ + 2`, real `α, η, s` and complex `z, ρ`. Put
$k=\mu+z$ and $c=\alpha s\eta e^{-\tau_0 z}$. If $k^2\ne\rho^2$, the complex-linear variation
with slope `s`, applied to the history $e^{z\theta}\cosh(\rho y)$, has value
$$\frac{2c\,[k\cosh(\rho x)-e^{-k}\cosh(kx)(k\cosh\rho+\rho\sinh\rho)]}{k^2-\rho^2}$$
at every `x ∈ [-1,1]`, including both endpoints. No Neumann condition is imposed. -/
theorem variation_cosh (p : Field) (s : ℝ) (z ρ : ℂ) (x : Site)
    (hn : ((p.μ : ℂ) + z) ^ 2 ≠ ρ ^ 2) :
    let k := (p.μ : ℂ) + z
    let c := ((p.α * s * p.η : ℝ) : ℂ) * exp (-p.offset * z)
    variation ℂ p s (modeHistory p z (fun y => cosh (ρ * y)) (by fun_prop)) x =
      2 * c * (k * cosh (ρ * (x : ℝ)) - exp (-k) * cosh (k * (x : ℝ)) *
        (k * cosh ρ + ρ * sinh ρ)) / (k ^ 2 - ρ ^ 2) := by
  dsimp only
  have hi := hyperbolicIntegral false _ _ hn x
  simp only [Bool.false_eq_true, ↓reduceIte] at hi
  rw [variation_mode, hi]
  ring

/-- Take `μ > 0`, `τ₀ = offset ≥ 0`, `h ≥ τ₀ + 2`, real `α, η, s` and complex `z, ρ`. Put
$k=\mu+z$ and $c=\alpha s\eta e^{-\tau_0 z}$. If $k^2\ne\rho^2$, the complex-linear variation
with slope `s`, applied to the history $e^{z\theta}\sinh(\rho y)$, has value
$$\frac{2c\,[k\sinh(\rho x)-e^{-k}\sinh(kx)(\rho\cosh\rho+k\sinh\rho)]}{k^2-\rho^2}$$
at every `x ∈ [-1,1]`, including both endpoints. This does not assert an eigenfunction criterion. -/
theorem variation_sinh (p : Field) (s : ℝ) (z ρ : ℂ) (x : Site)
    (hn : ((p.μ : ℂ) + z) ^ 2 ≠ ρ ^ 2) :
    let k := (p.μ : ℂ) + z
    let c := ((p.α * s * p.η : ℝ) : ℂ) * exp (-p.offset * z)
    variation ℂ p s (modeHistory p z (fun y => sinh (ρ * y)) (by fun_prop)) x =
      2 * c * (k * sinh (ρ * (x : ℝ)) - exp (-k) * sinh (k * (x : ℝ)) *
        (ρ * cosh ρ + k * sinh ρ)) / (k ^ 2 - ρ ^ 2) := by
  dsimp only
  have hi := hyperbolicIntegral true _ _ hn x
  simp only [↓reduceIte] at hi
  rw [variation_mode, hi]
  ring

private theorem profileDeriv (a b ρ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * cosh (ρ * y) + b * sinh (ρ * y))
      (b * ρ * cosh (ρ * x) + a * ρ * sinh (ρ * x)) x := by
  have hr := (hasDerivAt_id ((x : ℝ) : ℂ)).const_mul ρ
  convert (((hr.ccosh.const_mul a).add (hr.csinh.const_mul b)).comp_ofReal) using 1 <;>
    simp [id_eq]; ring

/-- The pointwise characteristic expression `z q − (d q″ − α q) − K_z q` on a continuous
spatial profile; its interpretation as a differential expression requires a twice
differentiable profile. This definition does not require or impose boundary conditions. -/
@[expose] def residual (p : Field) (s : ℝ) (z : ℂ) (q : ℝ → ℂ) (hq : Continuous q)
    (x : Site) : ℂ := z * q x - (p.d * deriv (deriv q) x - p.α * q x) -
      variation ℂ p s (modeHistory p z q hq) x

/-- Even and odd profiles have second derivative `ρ² q`. Hence their interior characteristic
expression subtracts the delayed input from `(α + z − d ρ²)q`, independently of any endpoint
constraint; the formula uses the smooth profiles' extensions also at the endpoints. -/
theorem residual_profile (p : Field) (s : ℝ) (z a b ρ : ℂ) (x : Site) :
    let q := fun y : ℝ => a * cosh (ρ * y) + b * sinh (ρ * y)
    residual p s z q (by fun_prop) x = (p.α + z - p.d * ρ ^ 2) * q x -
      variation ℂ p s (modeHistory p z q (by fun_prop)) x := by
  dsimp only [residual]
  have h₁ : deriv (fun y : ℝ => a * cosh (ρ * y) + b * sinh (ρ * y)) =
      fun y : ℝ => b * ρ * cosh (ρ * y) + a * ρ * sinh (ρ * y) := funext fun y =>
    (profileDeriv a b ρ y).deriv
  rw [h₁, (profileDeriv (b * ρ) (a * ρ) ρ x).deriv]
  ring

/-- For arbitrary complex `a, b, ρ`, let $q(x)=a\cosh(\rho x)+b\sinh(\rho x)$ for real `x`.
The two Neumann conditions $q'(-1)=q'(1)=0$ hold if and only if both endpoint equations hold:
$b\rho\cosh\rho-a\rho\sinh\rho=0$ at `−1` and $b\rho\cosh\rho+a\rho\sinh\rho=0$ at `1`.
No nonresonance or interior equation is assumed. -/
theorem neumann_profile_iff (a b ρ : ℂ) :
    let q := fun y : ℝ => a * cosh (ρ * y) + b * sinh (ρ * y)
    (deriv q (-1) = 0 ∧ deriv q 1 = 0) ↔
      b * ρ * cosh ρ - a * ρ * sinh ρ = 0 ∧ b * ρ * cosh ρ + a * ρ * sinh ρ = 0 := by
  dsimp only
  rw [(profileDeriv a b ρ (-1)).deriv, (profileDeriv a b ρ 1).deriv]
  simp [sub_eq_add_neg]

end
end
end Domains.Biology.Neuroscience.DelayedDiffusiveKernel
