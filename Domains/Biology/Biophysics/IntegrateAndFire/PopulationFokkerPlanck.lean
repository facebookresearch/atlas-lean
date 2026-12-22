/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Population Fokker–Planck equation for leaky integrate-and-fire neurons

The membrane-potential density `p(v, t)` of a population of leaky integrate-and-fire neurons, in the
mean-field and diffusion approximations, is given by a weak forward balance against smooth
compactly supported test functions: Ornstein–Uhlenbeck drift and diffusion below the threshold
`θ`, loss of mass at `θ` at the firing rate `Q(t)`, and reinjection at the reset `Vr` at the
delayed rate `Q(t - tref)`. This file proves `lif_fokkerPlanck`, which derives from that balance
and explicit regularity hypotheses:

* the pointwise Fokker–Planck equation away from the reset, by integration by parts against test
  functions supported near a point and the fundamental lemma of the calculus of variations;
* the flux form of the equation, with the reset source, by one integration by parts across the
  reset, where the density is continuous and its derivative has one-sided limits;
* the absorbing threshold `p(θ) = 0` and the firing rate as the flux through the threshold, from
  test functions with prescribed value and slope at `θ`;
* conservation of active and refractory neurons, from cutoff test functions equal to one on
  growing intervals and the fundamental theorem of calculus;
* the stationary profile, by solving the first-order equation for a flux equal to `0` below the
  reset and to the firing rate above it.

The density, its extension past the threshold, the drift, the flux and the stationary profile are
defined here as well.

Provenance: G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston, "The dynamic
brain: from spiking neurons to neural masses and cortical fields", PLoS Computational Biology 4(8)
(2008), e1000092, "Mean-Field Models"; N. Brunel and V. Hakim, "Fast global oscillations in
networks of integrate-and-fire neurons with low firing rates", Neural Computation 11 (1999),
1621–1671.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationFokkerPlanckWanted

open MeasureTheory Set Filter Topology intervalIntegral Function
open MathlibExt.Probability.FokkerPlanck
open scoped ContDiff Interval

/-- The extension of a density $p$ past the threshold $\theta$: $p(v)$ for $v \le \theta$, and
$p(\theta) + (v - \theta)\, p'(\theta^-)$ for $v > \theta$, with $p'(\theta^-)$ the left
derivative at $\theta$, taken to be $0$ when it does not exist. -/
noncomputable def extendDensity (θ : ℝ) (p : ℝ → ℝ) (v : ℝ) : ℝ :=
  if v ≤ θ then p v else p θ + (v - θ) * derivWithin p (Iic θ) θ

/-- The Ornstein–Uhlenbeck drift $b(x) = (V_L + \mu - x)/\tau$ on the real line (one coordinate),
with time constant $\tau$, leak potential $V_L$ and mean input $\mu$. -/
noncomputable def ouDrift (τ VL μ : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => (VL + μ - x 0) / τ

/-- The probability flux
$J(v) = \frac{V_L + \mu - v}{\tau}\, p(v) - \frac{\sigma^2}{2\tau}\, p'(v)$ of a density $p$,
where $p$ is first extended past $\theta$ as in `extendDensity`, so that at $v = \theta$ the
derivative is the left derivative. -/
noncomputable def populationFlux (τ VL θ μ σ : ℝ) (p : ℝ → ℝ) (v : ℝ) : ℝ :=
  MathlibExt.Probability.FokkerPlanck.flux (σ ^ 2 / (2 * τ)) (ouDrift τ VL μ)
    (fun x => extendDensity θ p (x 0)) (fun _ => v) 0

/-- The stationary profile $\frac{2 q \tau}{\sigma} e^{-x^2} \int_x^y H(u - r)\, e^{u^2}\, du$ with
delayed-reset rate $q$, where $x = (v - V_L - \mu)/\sigma$, $y = (\theta - V_L - \mu)/\sigma$,
$r = (V_r - V_L - \mu)/\sigma$, and $H$ is the Heaviside step with $H(0) = 1$. -/
noncomputable def stationaryProfile (τ VL θ Vr μ σ q v : ℝ) : ℝ :=
  (2 * q * τ / σ) * Real.exp (-((v - VL - μ) ^ 2) / σ ^ 2) *
    ∫ u in ((v - VL - μ) / σ)..((θ - VL - μ) / σ),
      (Ici ((Vr - VL - μ) / σ)).indicator (fun _ => (1 : ℝ)) u * Real.exp (u ^ 2)


/-- The weak balance at a fixed time, for a density `f`, its time derivative `g`, drift centre `c`,
time constant `τ`, diffusion `D`, reinjection rate `Qa` at `Vr` and firing rate `Qb` at `θ`. -/
private def Balance (f g : ℝ → ℝ) (θ Vr c τ D Qa Qb : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ v in Iio θ, g v * φ v) =
      (∫ v in Iio θ, f v * ((c - v) / τ * deriv φ v + D * deriv (deriv φ) v)) +
        Qa * φ Vr - Qb * φ θ

private lemma deriv_eq_zero_of_not_mem_tsupport {φ : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport φ) :
    deriv φ x = 0 := by
  have : x ∉ support (deriv φ) := fun h => hx (support_deriv_subset h)
  simpa using this

private lemma deriv2_eq_zero_of_not_mem_tsupport {φ : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport φ) :
    deriv (deriv φ) x = 0 := by
  have h1 : x ∉ tsupport (deriv φ) := fun h => hx (tsupport_deriv_subset h)
  exact deriv_eq_zero_of_not_mem_tsupport h1

/-- For a test function supported in `[a, b] ⊆ Iio θ`, the integral over `Iio θ` of `F * φ` is
the interval integral over `[a, b]`. -/
private lemma setIntegral_Iio_eq_interval {F : ℝ → ℝ} {θ a b : ℝ} (hab : a ≤ b) (hbθ : b < θ)
    (hF : ∀ x, x ∉ Icc a b → F x = 0) :
    (∫ v in Iio θ, F v) = ∫ v in a..b, F v := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have h1 : (∫ v in Iio θ, F v) = ∫ v, F v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply hF
    intro hx'
    exact hx (lt_of_le_of_lt hx'.2 hbθ)
  have h2 : (∫ v in Icc a b, F v) = ∫ v, F v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact hF x hx
  rw [h1, h2]


private lemma integral_eq_interval {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x, x ∉ Icc a b → F x = 0) :
    (∫ v, F v) = ∫ v in a..b, F v := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x hx)).symm

/-- Integration by parts against a smooth function vanishing at both endpoints. -/
private lemma ibp {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (deriv u x) x) (hu' : ContinuousOn (deriv u) (Icc a b))
    (hv : ContDiff ℝ ∞ v) (hva : v a = 0) (hvb : v b = 0) :
    (∫ x in a..b, u x * deriv v x) = -∫ x in a..b, deriv u x * v x := by
  have hI : uIcc a b = Icc a b := uIcc_of_le hab
  have hv1 : ∀ x, HasDerivAt v (deriv v x) x := fun x =>
    ((hv.differentiable (by simp)) x).hasDerivAt
  have hdv : Continuous (deriv v) := hv.continuous_deriv (by simp)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx => hu x (hI ▸ hx))
    (fun x _ => hv1 x) (hu'.intervalIntegrable_of_Icc hab) (hdv.intervalIntegrable _ _)]
  simp [hva, hvb]

private lemma contDiff_deriv_of_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (deriv φ) := by
  simpa using hφ.iterate_deriv 1

/-- Away from the reset and the threshold, the weak balance gives the pointwise
Fokker–Planck equation. -/
private theorem local_pde {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ}
    (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr})) (hg : ContinuousOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D Qa Qb) {v : ℝ} (hv : v ∈ Iio θ \ {Vr}) :
    g v = D * deriv (deriv f) v + deriv (fun w => (w - c) / τ * f w) v := by
  set U := Iio θ \ {Vr} with hUdef
  have hUo : IsOpen U := isOpen_Iio.sdiff isClosed_singleton
  set h : ℝ → ℝ := fun w => (w - c) / τ * f w with hh
  have hh2 : ContDiffOn ℝ 2 h U :=
    ((contDiffOn_id.sub contDiffOn_const).div_const τ).mul hf
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hUo (by norm_num)
  have hdf : ∀ x ∈ U, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)).hasDerivAt
  have hddf : ∀ x ∈ U, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx =>
    ((hf1.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)).hasDerivAt
  have hdh : ∀ x ∈ U, HasDerivAt h (deriv h x) x := fun x hx =>
    ((hh2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)).hasDerivAt
  have hcf : ContinuousOn f U := hf.continuousOn
  have hcdf : ContinuousOn (deriv f) U := hf.continuousOn_deriv_of_isOpen hUo (by norm_num)
  have hcddf : ContinuousOn (deriv (deriv f)) U :=
    hf1.continuousOn_deriv_of_isOpen hUo (by norm_num)
  have hch : ContinuousOn h U := hh2.continuousOn
  have hcdh : ContinuousOn (deriv h) U := hh2.continuousOn_deriv_of_isOpen hUo (by norm_num)
  have hgU : ContinuousOn g U := hg.mono sdiff_subset
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo v hv
  set a := v - r / 2 with ha
  set b := v + r / 2 with hb
  have hab : a ≤ b := by linarith
  have hIccU : Icc a b ⊆ U := fun x hx => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hbθ : b < θ := (hIccU ⟨hab, le_rfl⟩).1
  set F : ℝ → ℝ := fun w => g w - (D * deriv (deriv f) w + deriv h w) with hF
  have hFc : ContinuousOn F U := hgU.sub ((continuousOn_const.mul hcddf).add hcdh)
  have hint : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∫ x, φ x • F x = 0 := by
    intro φ hφ hφc hφs
    have hout : ∀ x, x ∉ Icc a b → x ∉ tsupport φ := fun x hx h' =>
      hx (Ioo_subset_Icc_self (hφs h'))
    have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have hVr : φ Vr = 0 := hφ0 _ (fun h' => (hIccU (Ioo_subset_Icc_self (hφs h'))).2 rfl)
    have hθ : φ θ = 0 := hφ0 _ (fun h' => lt_irrefl θ (hIccU (Ioo_subset_Icc_self (hφs h'))).1)
    have hφa : φ a = 0 := hφ0 _ (fun h' => lt_irrefl _ (hφs h').1)
    have hφb : φ b = 0 := hφ0 _ (fun h' => lt_irrefl _ (hφs h').2)
    have hdφa : deriv φ a = 0 :=
      deriv_eq_zero_of_not_mem_tsupport (fun h' => lt_irrefl _ (hφs h').1)
    have hdφb : deriv φ b = 0 :=
      deriv_eq_zero_of_not_mem_tsupport (fun h' => lt_irrefl _ (hφs h').2)
    have hB := hbal φ hφ hφc
    rw [hVr, hθ, mul_zero, mul_zero, add_zero, sub_zero] at hB
    rw [setIntegral_Iio_eq_interval hab hbθ (fun x hx => by simp [hφ0 x (hout x hx)]),
      setIntegral_Iio_eq_interval hab hbθ (fun x hx => by
        simp [deriv_eq_zero_of_not_mem_tsupport (hout x hx),
          deriv2_eq_zero_of_not_mem_tsupport (hout x hx)])] at hB
    have hcφ : Continuous φ := hφ.continuous
    have hcdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hcddφ : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_smooth hφ).continuous_deriv (by simp)
    have hfI : ∀ x ∈ Icc a b, HasDerivAt f (deriv f x) x := fun x hx => hdf x (hIccU hx)
    have hdfI : ∀ x ∈ Icc a b, HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      fun x hx => hddf x (hIccU hx)
    have hhI : ∀ x ∈ Icc a b, HasDerivAt h (deriv h x) x := fun x hx => hdh x (hIccU hx)
    have e1 := ibp hab hfI (hcdf.mono hIccU) (contDiff_deriv_of_smooth hφ) hdφa hdφb
    have e2 := ibp hab hdfI (hcddf.mono hIccU) hφ hφa hφb
    have e3 := ibp hab hhI (hcdh.mono hIccU) hφ hφa hφb
    have ii : ∀ G : ℝ → ℝ, ContinuousOn G (Icc a b) → IntervalIntegrable G volume a b :=
      fun G hG => hG.intervalIntegrable_of_Icc hab
    have hsplit : (∫ x in a..b, f x * ((c - x) / τ * deriv φ x + D * deriv (deriv φ) x)) =
        -(∫ x in a..b, h x * deriv φ x) + D * ∫ x in a..b, f x * deriv (deriv φ) x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_add]
      · congr 1; ext x; simp only [hh]; ring
      · exact (ii _ ((hch.mono hIccU).mul hcdφ.continuousOn)).neg
      · exact (ii _ ((hcf.mono hIccU).mul hcddφ.continuousOn)).const_mul _
    rw [integral_eq_interval hab (fun x hx => by simp [hφ0 x (hout x hx)])]
    have i1 : IntervalIntegrable (fun x => g x * φ x) volume a b :=
      ii _ ((hgU.mono hIccU).mul hcφ.continuousOn)
    have i2 : IntervalIntegrable (fun x => deriv (deriv f) x * φ x) volume a b :=
      ii _ ((hcddf.mono hIccU).mul hcφ.continuousOn)
    have i3 : IntervalIntegrable (fun x => deriv h x * φ x) volume a b :=
      ii _ ((hcdh.mono hIccU).mul hcφ.continuousOn)
    have hsplit2 : (∫ x in a..b, φ x • F x) = (∫ x in a..b, g x * φ x) -
        (D * ∫ x in a..b, deriv (deriv f) x * φ x) - ∫ x in a..b, deriv h x * φ x := by
      have : (∫ x in a..b, φ x • F x) = ∫ x in a..b,
          (g x * φ x - D * (deriv (deriv f) x * φ x) - deriv h x * φ x) := by
        congr 1; ext x; simp only [hF, smul_eq_mul]; ring
      rw [this, intervalIntegral.integral_sub (i1.sub (i2.const_mul D)) i3,
        intervalIntegral.integral_sub i1 (i2.const_mul D), intervalIntegral.integral_const_mul]
    rw [hsplit2, hB, hsplit, e1, e2, e3]
    ring
  have hloc : LocallyIntegrableOn F (Ioo a b) :=
    (hFc.mono (Ioo_subset_Icc_self.trans hIccU)).locallyIntegrableOn measurableSet_Ioo
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hint
  have hae' : F =ᵐ[volume.restrict (Ioo a b)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with x hx hxI using hx hxI
  have heq := Measure.eqOn_of_ae_eq hae' (hFc.mono (Ioo_subset_Icc_self.trans hIccU))
    continuousOn_const
    (by rw [interior_Ioo]; exact subset_closure)
  have hvI : v ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have := heq hvI
  simp only [hF, Pi.zero_apply] at this
  linarith

/-- The negative flux `K = D f' + (w - c) / τ f`. -/
private noncomputable def negFlux (f : ℝ → ℝ) (c τ D : ℝ) (w : ℝ) : ℝ :=
  D * deriv f w + (w - c) / τ * f w

private theorem negFlux_hasDerivAt {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ}
    (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr})) (hg : ContinuousOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D Qa Qb) {w : ℝ} (hw : w ∈ Iio θ \ {Vr}) :
    HasDerivAt (negFlux f c τ D) (g w) w := by
  have hUo : IsOpen (Iio θ \ {Vr}) := isOpen_Iio.sdiff isClosed_singleton
  have hh2 : ContDiffOn ℝ 2 (fun w => (w - c) / τ * f w) (Iio θ \ {Vr}) :=
    ((contDiffOn_id.sub contDiffOn_const).div_const τ).mul hf
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Iio θ \ {Vr}) := hf.deriv_of_isOpen hUo (by norm_num)
  have h1 : HasDerivAt (deriv f) (deriv (deriv f) w) w :=
    ((hf1.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hw)).hasDerivAt
  have h2 : HasDerivAt (fun w => (w - c) / τ * f w) (deriv (fun w => (w - c) / τ * f w) w) w :=
    ((hh2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hw)).hasDerivAt
  rw [local_pde hf hg hbal hw]
  exact (h1.const_mul D).add h2

/-- On an order-connected piece of `Iio θ \ {Vr}`, the negative flux changes by the integral
of the time derivative. -/
private theorem negFlux_eq_add_integral {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ}
    (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr})) (hg : ContinuousOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D Qa Qb) {C : Set ℝ} (hC : C.OrdConnected)
    (hCU : C ⊆ Iio θ \ {Vr}) {x y : ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    negFlux f c τ D y = negFlux f c τ D x + ∫ z in x..y, g z := by
  have hsub : uIcc x y ⊆ C := hC.uIcc_subset hx hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => negFlux_hasDerivAt hf hg hbal (hCU (hsub hz)))
    ((hg.mono (hsub.trans (hCU.trans sdiff_subset))).intervalIntegrable)]
  ring

private lemma deriv_eq_negFlux {f : ℝ → ℝ} {c τ D : ℝ} (hD : D ≠ 0) (w : ℝ) :
    deriv f w = (negFlux f c τ D w - (w - c) / τ * f w) / D := by
  unfold negFlux; field_simp; ring

private lemma intervalIntegrable_of_eqOn_Ioo {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : ContinuousOn G (Icc a b)) (h : EqOn G F (Ioo a b)) :
    IntervalIntegrable F volume a b := by
  apply (hG.intervalIntegrable_of_Icc hab).congr_uIoo
  rw [uIoo_of_le hab]; exact h

/-- `f'` agrees on `(x, y)` with a function continuous on `[x, y]`, for `[x, y]` inside the
closure of a piece of `Iio θ \ {Vr}` on which the negative flux has the integral form. -/
private theorem deriv_eqOn_continuous {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ} (hD : D ≠ 0)
    (hfc : ContinuousOn f (Iic θ))
    (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr})) (hg : ContinuousOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D Qa Qb) {C : Set ℝ} (hC : C.OrdConnected)
    (hCU : C ⊆ Iio θ \ {Vr}) {x y z : ℝ} (hz : z ∈ C) (hIoo : Ioo x y ⊆ C)
    (hyθ : y ≤ θ) (hgi : IntervalIntegrable g volume (min x z) (max y z)) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc x y) ∧ EqOn G (deriv f) (Ioo x y) := by
  refine ⟨fun w => (negFlux f c τ D z + (∫ u in z..w, g u) - (w - c) / τ * f w) / D, ?_, ?_⟩
  · have hprim : ContinuousOn (fun w => ∫ u in z..w, g u) (Icc x y) := by
      have hz' : z ∈ uIcc (min x z) (max y z) := by
        rw [uIcc_of_le (min_le_right x z |>.trans (le_max_right y z))]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
      refine (intervalIntegral.continuousOn_primitive_interval' hgi hz').mono ?_
      rw [uIcc_of_le (min_le_right x z |>.trans (le_max_right y z))]
      exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    have hfI : ContinuousOn f (Icc x y) := hfc.mono (fun w hw => hw.2.trans hyθ)
    exact ((continuousOn_const.add hprim).sub
      (((continuousOn_id.sub continuousOn_const).div_const τ).mul hfI)).div_const D
  · intro w hw
    simp only
    rw [deriv_eq_negFlux hD w, negFlux_eq_add_integral hf hg hbal hC hCU hz (hIoo hw)]

private lemma exists_Ioo_of_tsupport {φ : ℝ → ℝ} {θ Vr : ℝ} (hφc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Iio θ) (hVr : Vr < θ) :
    ∃ a b, a < Vr ∧ Vr < b ∧ b < θ ∧ tsupport φ ⊆ Ioo a b := by
  by_cases hne : (tsupport φ).Nonempty
  · have hK : IsCompact (tsupport φ) := hφc
    have hM : sSup (tsupport φ) ∈ tsupport φ := hK.sSup_mem hne
    have hMθ : sSup (tsupport φ) < θ := hs hM
    refine ⟨min (sInf (tsupport φ)) Vr - 1, (max (sSup (tsupport φ)) Vr + θ) / 2,
      by linarith [min_le_right (sInf (tsupport φ)) Vr],
      by linarith [le_max_right (sSup (tsupport φ)) Vr, max_lt hMθ hVr],
      by linarith [max_lt hMθ hVr], fun x hx => ⟨?_, ?_⟩⟩
    · linarith [csInf_le hK.bddBelow hx, min_le_left (sInf (tsupport φ)) Vr]
    · linarith [le_csSup hK.bddAbove hx, le_max_left (sSup (tsupport φ)) Vr,
        max_lt hMθ hVr]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨Vr - 1, (Vr + θ) / 2, by linarith, by linarith, by linarith, by simp [hne]⟩

private lemma integrableOn_Iio_of_intervalIntegrable {F : ℝ → ℝ} {a b θ : ℝ}
    (hF : IntervalIntegrable F volume a b) (h0 : ∀ x, x ∉ Icc a b → F x = 0) :
    IntegrableOn F (Iio θ) := by
  have h1 : IntegrableOn F (Icc a b) := (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 hF.1
  have hsupp : support F ⊆ Icc a b := fun x hx => by
    by_contra h; exact hx (h0 x h)
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).1 h1).integrableOn

/-- The weak flux form of the balance below the threshold. -/
private theorem weak_flux {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ} (hD : D ≠ 0) (hreset : Vr < θ)
    (hfc : ContinuousOn f (Iic θ)) (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr}))
    (hg : ContinuousOn g (Iio θ)) (hbal : Balance f g θ Vr c τ D Qa Qb)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Iio θ) :
    IntegrableOn (fun v => ((c - v) / τ * f v - D * deriv f v) * deriv φ v) (Iio θ) ∧
    (∫ v in Iio θ, g v * φ v) =
      (∫ v in Iio θ, ((c - v) / τ * f v - D * deriv f v) * deriv φ v) + Qa * φ Vr := by
  obtain ⟨a, b, haVr, hVrb, hbθ, hsub⟩ := exists_Ioo_of_tsupport hφc hφs hreset
  have hab : a ≤ b := by linarith
  have hUo : IsOpen (Iio θ \ {Vr}) := isOpen_Iio.sdiff isClosed_singleton
  have hdf : ∀ x ∈ Iio θ \ {Vr}, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)).hasDerivAt
  have hout : ∀ x, x ∉ Icc a b → x ∉ tsupport φ := fun x hx h' =>
    hx (Ioo_subset_Icc_self (hsub h'))
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hθ0 : φ θ = 0 := hφ0 _ (fun h' => lt_irrefl θ (hφs h'))
  have hdφa : deriv φ a = 0 := deriv_eq_zero_of_not_mem_tsupport (fun h' => lt_irrefl _ (hsub h').1)
  have hdφb : deriv φ b = 0 := deriv_eq_zero_of_not_mem_tsupport (fun h' => lt_irrefl _ (hsub h').2)
  have hcφ : Continuous φ := hφ.continuous
  have hdφ : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable (by simp)) x).hasDerivAt
  have hcdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hddφ : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x =>
    (((contDiff_deriv_of_smooth hφ).differentiable (by simp)) x).hasDerivAt
  have hcddφ : Continuous (deriv (deriv φ)) :=
    (contDiff_deriv_of_smooth hφ).continuous_deriv (by simp)
  -- integrability of `f'` on both sides of the reset
  have hgI : ∀ x y, x ≤ y → y < θ → IntervalIntegrable g volume x y := fun x y hxy hy =>
    (hg.mono (fun w (hw : w ∈ Icc x y) => lt_of_le_of_lt hw.2 hy)).intervalIntegrable_of_Icc hxy
  obtain ⟨G1, hG1c, hG1⟩ := deriv_eqOn_continuous (z := a) hD hfc hf hg hbal
    (C := Iio Vr) ordConnected_Iio (fun w (hw : w ∈ Iio Vr) => ⟨lt_trans hw hreset, ne_of_lt hw⟩)
    haVr (fun w (hw : w ∈ Ioo a Vr) => hw.2) hreset.le (by
      rw [min_self, max_eq_left haVr.le]; exact hgI a Vr haVr.le hreset)
  obtain ⟨G2, hG2c, hG2⟩ := deriv_eqOn_continuous (z := b) hD hfc hf hg hbal
    (C := Ioo Vr θ) ordConnected_Ioo (fun w (hw : w ∈ Ioo Vr θ) => ⟨hw.2, ne_of_gt hw.1⟩)
    ⟨hVrb, hbθ⟩ (fun w (hw : w ∈ Ioo Vr b) => ⟨hw.1, lt_trans hw.2 hbθ⟩) hbθ.le (by
      rw [min_eq_left hVrb.le, max_self]; exact hgI Vr b hVrb.le hbθ)
  have hi1 : IntervalIntegrable (deriv f) volume a Vr :=
    intervalIntegrable_of_eqOn_Ioo haVr.le hG1c hG1
  have hi2 : IntervalIntegrable (deriv f) volume Vr b :=
    intervalIntegrable_of_eqOn_Ioo hVrb.le hG2c hG2
  have hcf1 : ContinuousOn f [[a, Vr]] := hfc.mono (by
    rw [uIcc_of_le haVr.le]; exact fun w hw => hw.2.trans hreset.le)
  have hcf2 : ContinuousOn f [[Vr, b]] := hfc.mono (by
    rw [uIcc_of_le hVrb.le]; exact fun w hw => hw.2.trans hbθ.le)
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcf1
    hcdφ.continuousOn (fun x hx => hdf x (by
      rw [min_eq_left haVr.le, max_eq_right haVr.le] at hx
      exact ⟨lt_trans hx.2 hreset, ne_of_lt hx.2⟩)) (fun x _ => hddφ x) hi1
    (hcddφ.intervalIntegrable _ _)
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcf2
    hcdφ.continuousOn (fun x hx => hdf x (by
      rw [min_eq_left hVrb.le, max_eq_right hVrb.le] at hx
      exact ⟨lt_trans hx.2 hbθ, ne_of_gt hx.1⟩)) (fun x _ => hddφ x) hi2
    (hcddφ.intervalIntegrable _ _)
  have hcfab : ContinuousOn f (Icc a b) := hfc.mono (fun w hw => hw.2.trans hbθ.le)
  have iffd : ∀ x y, IntervalIntegrable (deriv f) volume x y →
      IntervalIntegrable (fun v => deriv f v * deriv φ v) volume x y := fun x y h =>
    h.mul_continuousOn hcdφ.continuousOn
  have hfφ'' : ∀ x y, x ≤ y → y ≤ b → a ≤ x →
      IntervalIntegrable (fun v => f v * deriv (deriv φ) v) volume x y := fun x y hxy hy hx =>
    ((hcfab.mono (Icc_subset_Icc hx hy)).mul hcddφ.continuousOn).intervalIntegrable_of_Icc hxy
  have hsum : (∫ v in a..b, f v * deriv (deriv φ) v) = -∫ v in a..b, deriv f v * deriv φ v := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfφ'' a Vr haVr.le hVrb.le le_rfl)
        (hfφ'' Vr b hVrb.le le_rfl haVr.le),
      ← intervalIntegral.integral_add_adjacent_intervals (iffd a Vr hi1) (iffd Vr b hi2), e1, e2,
      hdφa, hdφb]
    ring
  have hi12 : IntervalIntegrable (deriv f) volume a b := hi1.trans hi2
  have hJ : IntervalIntegrable (fun v => ((c - v) / τ * f v - D * deriv f v) * deriv φ v)
      volume a b := by
    have h1 : IntervalIntegrable (fun v => (c - v) / τ * f v * deriv φ v) volume a b :=
      ((((continuousOn_const.sub continuousOn_id).div_const τ).mul hcfab).mul
        hcdφ.continuousOn).intervalIntegrable_of_Icc hab
    have h2 := (iffd a b hi12).const_mul D
    refine (h1.sub h2).congr ?_
    intro x _; simp only; ring
  have hJ0 : ∀ x, x ∉ Icc a b →
      ((c - x) / τ * f x - D * deriv f x) * deriv φ x = 0 := fun x hx => by
    simp [deriv_eq_zero_of_not_mem_tsupport (hout x hx)]
  refine ⟨integrableOn_Iio_of_intervalIntegrable hJ hJ0, ?_⟩
  have hB := hbal φ hφ hφc
  rw [hθ0, mul_zero, sub_zero] at hB
  rw [hB, setIntegral_Iio_eq_interval hab hbθ (fun x hx => by
      simp [deriv_eq_zero_of_not_mem_tsupport (hout x hx),
        deriv2_eq_zero_of_not_mem_tsupport (hout x hx)]),
    setIntegral_Iio_eq_interval hab hbθ hJ0]
  congr 1
  have h1 : IntervalIntegrable (fun v => (c - v) / τ * f v * deriv φ v) volume a b :=
    ((((continuousOn_const.sub continuousOn_id).div_const τ).mul hcfab).mul
      hcdφ.continuousOn).intervalIntegrable_of_Icc hab
  have hrw1 : (∫ v in a..b, f v * ((c - v) / τ * deriv φ v + D * deriv (deriv φ) v)) =
      (∫ v in a..b, (c - v) / τ * f v * deriv φ v) +
        D * ∫ v in a..b, f v * deriv (deriv φ) v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1
      ((hfφ'' a b hab le_rfl le_rfl).const_mul D)]
    congr 1; ext v; ring
  have hrw2 : (∫ v in a..b, ((c - v) / τ * f v - D * deriv f v) * deriv φ v) =
      (∫ v in a..b, (c - v) / τ * f v * deriv φ v) -
        D * ∫ v in a..b, deriv f v * deriv φ v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1
      ((iffd a b hi12).const_mul D)]
    congr 1; ext v; ring
  rw [hrw1, hrw2, hsum]
  ring

private lemma setIntegral_Iio_eq_interval_right {F : ℝ → ℝ} {a θ : ℝ} (ha : a ≤ θ)
    (hF : ∀ x, x ≤ a → F x = 0) :
    (∫ v in Iio θ, F v) = ∫ v in a..θ, F v := by
  rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iio
      (fun x (hx : x ∈ Ioo a θ) => hx.2) (fun x (hx : x ∈ Iio θ \ Ioo a θ) => hF x (by
        by_contra h; exact hx.2 ⟨lt_of_not_ge h, hx.1⟩))]

/-- The negative flux continued to the threshold by its integral form from `a`. -/
private noncomputable def tnf (f g : ℝ → ℝ) (c τ D a w : ℝ) : ℝ :=
  negFlux f c τ D a + ∫ u in a..w, g u

/-- The weak identity at the threshold, for a test function vanishing up to `a`. -/
private theorem threshold_identity {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ} (hD : D ≠ 0)
    (hfc : ContinuousOn f (Iic θ)) (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr}))
    (hg : ContinuousOn g (Iio θ)) (hgi : IntegrableOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D Qa Qb) {a : ℝ} (hVra : Vr < a) (haθ : a < θ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioi a) :
    0 = D * f θ * deriv φ θ - (tnf f g c τ D a θ + Qb) * φ θ := by
  let K := fun w => negFlux f c τ D a + ∫ u in a..w, g u
  change 0 = D * f θ * deriv φ θ - (K θ + Qb) * φ θ
  have hUo : IsOpen (Iio θ \ {Vr}) := isOpen_Iio.sdiff isClosed_singleton
  have hIooU : Ioo a θ ⊆ Iio θ \ {Vr} := fun w hw => ⟨hw.2, ne_of_gt (lt_trans hVra hw.1)⟩
  have hdf : ∀ x ∈ Ioo a θ, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds (hIooU hx))).hasDerivAt
  have hgab : IntervalIntegrable g volume a θ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haθ.le).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).2
        (hgi.mono_set (fun w (hw : w ∈ Ioo a θ) => hw.2)))
  have hKc : ContinuousOn K (Icc a θ) := by
    have := intervalIntegral.continuousOn_primitive_interval' hgab
      (left_mem_uIcc : a ∈ uIcc a θ)
    rw [uIcc_of_le haθ.le] at this
    exact continuousOn_const.add this
  have hKeq : EqOn K (negFlux f c τ D) (Ico a θ) := fun w hw =>
    (negFlux_eq_add_integral hf hg hbal ordConnected_Ioo
      (fun x (hx : x ∈ Ioo Vr θ) => ⟨hx.2, ne_of_gt hx.1⟩) ⟨hVra, haθ⟩
      ⟨lt_of_lt_of_le hVra hw.1, hw.2⟩).symm
  have hKd : ∀ x ∈ Ioo a θ, HasDerivAt K (g x) x := fun x hx => by
    have h1 := negFlux_hasDerivAt hf hg hbal (hIooU hx)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hKeq ⟨hy.1.le, hy.2⟩
  set G : ℝ → ℝ := fun w => (K w - (w - c) / τ * f w) / D with hG
  have hfI : ContinuousOn f (Icc a θ) := hfc.mono (fun w hw => hw.2)
  have hGc : ContinuousOn G (Icc a θ) :=
    (hKc.sub (((continuousOn_id.sub continuousOn_const).div_const τ).mul hfI)).div_const D
  have hGeq : EqOn G (deriv f) (Ioo a θ) := fun w hw => by
    simp only [hG]; rw [deriv_eq_negFlux hD w, hKeq ⟨hw.1.le, hw.2⟩]
  have hfd : IntervalIntegrable (deriv f) volume a θ :=
    intervalIntegrable_of_eqOn_Ioo haθ.le hGc hGeq
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hle : ∀ x, x ≤ a → x ∉ tsupport φ := fun x hx h' => not_lt.2 hx (hφs h')
  have hVr0 : φ Vr = 0 := hφ0 _ (hle _ hVra.le)
  have hφa : φ a = 0 := hφ0 _ (hle _ le_rfl)
  have hdφa : deriv φ a = 0 := deriv_eq_zero_of_not_mem_tsupport (hle _ le_rfl)
  have hcφ : Continuous φ := hφ.continuous
  have hdφ : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable (by simp)) x).hasDerivAt
  have hcdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hddφ : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x =>
    (((contDiff_deriv_of_smooth hφ).differentiable (by simp)) x).hasDerivAt
  have hcddφ : Continuous (deriv (deriv φ)) :=
    (contDiff_deriv_of_smooth hφ).continuous_deriv (by simp)
  have hI : uIcc a θ = Icc a θ := uIcc_of_le haθ.le
  have hIoo : Ioo (min a θ) (max a θ) = Ioo a θ := by
    rw [min_eq_left haθ.le, max_eq_right haθ.le]
  -- integration by parts for `f φ''` and for `K φ'`
  have e1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (hI ▸ hfI)
    hcdφ.continuousOn (fun x hx => hdf x (hIoo ▸ hx)) (fun x _ => hddφ x) hfd
    (hcddφ.intervalIntegrable _ _)
  have e2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (hI ▸ hKc)
    hcφ.continuousOn (fun x hx => hKd x (hIoo ▸ hx)) (fun x _ => hdφ x) hgab
    (hcdφ.intervalIntegrable _ _)
  have hB := hbal φ hφ hφc
  rw [hVr0, mul_zero, add_zero,
    setIntegral_Iio_eq_interval_right haθ.le (fun x hx => by simp [hφ0 x (hle x hx)]),
    setIntegral_Iio_eq_interval_right haθ.le (fun x hx => by
      simp [deriv_eq_zero_of_not_mem_tsupport (hle x hx),
        deriv2_eq_zero_of_not_mem_tsupport (hle x hx)])] at hB
  have h1 : IntervalIntegrable (fun v => (c - v) / τ * f v * deriv φ v) volume a θ :=
    ((((continuousOn_const.sub continuousOn_id).div_const τ).mul hfI).mul
      hcdφ.continuousOn).intervalIntegrable_of_Icc haθ.le
  have h2 : IntervalIntegrable (fun v => f v * deriv (deriv φ) v) volume a θ :=
    (hfI.mul hcddφ.continuousOn).intervalIntegrable_of_Icc haθ.le
  have h3 : IntervalIntegrable (fun v => deriv f v * deriv φ v) volume a θ :=
    hfd.mul_continuousOn hcdφ.continuousOn
  have hrw1 : (∫ v in a..θ, f v * ((c - v) / τ * deriv φ v + D * deriv (deriv φ) v)) =
      (∫ v in a..θ, (c - v) / τ * f v * deriv φ v) +
        D * ∫ v in a..θ, f v * deriv (deriv φ) v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1
      (h2.const_mul D)]
    congr 1; ext v; ring
  have hrw2 : (∫ v in a..θ, K v * deriv φ v) =
      -((∫ v in a..θ, (c - v) / τ * f v * deriv φ v) -
        D * ∫ v in a..θ, deriv f v * deriv φ v) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1
      (h3.const_mul D), ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_uIoo
    intro v hv
    rw [uIoo_of_le haθ.le] at hv
    simp only
    rw [hKeq ⟨hv.1.le, hv.2⟩]
    unfold negFlux; ring
  rw [hrw1, e1, hdφa] at hB
  rw [hrw2, hφa] at e2
  linarith

private theorem left_deriv_at_threshold {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ} (hD : D ≠ 0)
    (hfc : ContinuousOn f (Iic θ)) (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr}))
    (hg : ContinuousOn g (Iio θ)) (hgi : IntegrableOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D Qa Qb) {a : ℝ} (hVra : Vr < a) (haθ : a < θ) :
    HasDerivWithinAt f ((tnf f g c τ D a θ - (θ - c) / τ * f θ) / D) (Iic θ) θ := by
  let K := fun w => negFlux f c τ D a + ∫ u in a..w, g u
  change HasDerivWithinAt f ((K θ - (θ - c) / τ * f θ) / D) (Iic θ) θ
  have hUo : IsOpen (Iio θ \ {Vr}) := isOpen_Iio.sdiff isClosed_singleton
  have hIooU : Ioo a θ ⊆ Iio θ \ {Vr} := fun w hw => ⟨hw.2, ne_of_gt (lt_trans hVra hw.1)⟩
  have hgab : IntervalIntegrable g volume a θ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haθ.le).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).2
        (hgi.mono_set (fun w (hw : w ∈ Ioo a θ) => hw.2)))
  have hKc : ContinuousOn K (Icc a θ) := by
    have := intervalIntegral.continuousOn_primitive_interval' hgab
      (left_mem_uIcc : a ∈ uIcc a θ)
    rw [uIcc_of_le haθ.le] at this
    exact continuousOn_const.add this
  have hKeq : EqOn K (negFlux f c τ D) (Ico a θ) := fun w hw =>
    (negFlux_eq_add_integral hf hg hbal ordConnected_Ioo
      (fun x (hx : x ∈ Ioo Vr θ) => ⟨hx.2, ne_of_gt hx.1⟩) ⟨hVra, haθ⟩
      ⟨lt_of_lt_of_le hVra hw.1, hw.2⟩).symm
  set G : ℝ → ℝ := fun w => (K w - (w - c) / τ * f w) / D with hG
  have hfI : ContinuousOn f (Icc a θ) := hfc.mono (fun w hw => hw.2)
  have hGc : ContinuousOn G (Icc a θ) :=
    (hKc.sub (((continuousOn_id.sub continuousOn_const).div_const τ).mul hfI)).div_const D
  have hGeq : EqOn G (deriv f) (Ioo a θ) := fun w hw => by
    simp only [hG]; rw [deriv_eq_negFlux hD w, hKeq ⟨hw.1.le, hw.2⟩]
  have hdiff : DifferentiableOn ℝ f (Ioo a θ) :=
    (hf.differentiableOn (by norm_num)).mono hIooU
  have hlim : Tendsto (fun x => deriv f x) (𝓝[<] θ) (𝓝 (G θ)) := by
    have hGt : Tendsto G (𝓝[Icc a θ] θ) (𝓝 (G θ)) := hGc θ ⟨haθ.le, le_rfl⟩
    have hle : 𝓝[<] θ ≤ 𝓝[Icc a θ] θ :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT haθ) Ioo_subset_Icc_self)
    refine (hGt.mono_left hle).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT haθ] with w hw using hGeq hw
  exact hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
    ((hfc θ (Set.mem_Iic.2 le_rfl)).mono (fun w hw => hw.2.le)) (Ioo_mem_nhdsLT haθ) hlim

/-- At the threshold the density vanishes and its left derivative gives the firing rate. -/
private theorem threshold {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ} (hD : 0 < D) (hreset : Vr < θ)
    (hfc : ContinuousOn f (Iic θ)) (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr}))
    (hg : ContinuousOn g (Iio θ)) (hgi : IntegrableOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D Qa Qb) :
    f θ = 0 ∧ HasDerivWithinAt f (-Qb / D) (Iic θ) θ := by
  set a := (Vr + θ) / 2 with ha
  have hVra : Vr < a := by linarith
  have haθ : a < θ := by linarith
  set δ := (θ - a) / 2 with hδ
  have hδpos : 0 < δ := by linarith
  let β : ContDiffBump θ := ⟨δ / 2, δ, by linarith, by linarith⟩
  have hβs : tsupport β ⊆ Ioi a := by
    rw [β.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change a < x
    have : β.rOut = δ := rfl
    linarith [hx.1]
  have hβθ : β θ = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    change (0 : ℝ) ≤ δ / 2; linarith))
  have hβd : ContDiff ℝ ∞ β := β.contDiff
  have hβc : HasCompactSupport β := β.hasCompactSupport
  set φ₁ : ℝ → ℝ := fun x => (x - θ) * β x with hφ₁
  have hφ₁d : ContDiff ℝ ∞ φ₁ := (contDiff_id.sub contDiff_const).mul hβd
  have hφ₁c : HasCompactSupport φ₁ := hβc.mul_left
  have hφ₁s : tsupport φ₁ ⊆ Ioi a := (tsupport_mul_subset_right).trans hβs
  have hφ₁θ : φ₁ θ = 0 := by simp [hφ₁]
  have hφ₁' : deriv φ₁ θ = 1 := by
    have h1 : HasDerivAt (fun x : ℝ => x - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
    have h2 : HasDerivAt β (deriv β θ) θ :=
      ((hβd.differentiable (by simp)) θ).hasDerivAt
    have h3 : HasDerivAt φ₁ (1 * β θ + (θ - θ) * deriv β θ) θ := h1.mul h2
    rw [h3.deriv]
    simp [hβθ]
  have i1 := threshold_identity hD.ne' hfc hf hg hgi hbal hVra haθ hφ₁d hφ₁c hφ₁s
  rw [hφ₁θ, hφ₁', mul_zero, sub_zero, mul_one] at i1
  have hfθ : f θ = 0 := by
    rcases mul_eq_zero.1 i1.symm with h | h
    · exact absurd h hD.ne'
    · exact h
  have i2 := threshold_identity hD.ne' hfc hf hg hgi hbal hVra haθ hβd hβc hβs
  rw [hβθ, hfθ, mul_zero, zero_mul, mul_one, zero_sub] at i2
  have hK : tnf f g c τ D a θ = -Qb := by linarith
  refine ⟨hfθ, ?_⟩
  have := left_deriv_at_threshold hD.ne' hfc hf hg hgi hbal hVra haθ
  rwa [hK, hfθ, mul_zero, sub_zero] at this

private lemma deriv_eq_zero_off_Icc {F : ℝ → ℝ} (hF : ∀ y, y ∉ Icc (0 : ℝ) 1 → F y = 0) {y : ℝ}
    (hy : y ∉ Icc (0 : ℝ) 1) : deriv F y = 0 := by
  have hopen : IsOpen (Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
  have : F =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hy] with z hz using hF z hz
  rw [this.deriv_eq, deriv_const]

private lemma smoothTransition_off_Icc (y : ℝ) (hy : y ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition y = 0 := by
  rcases not_and_or.1 hy with h | h
  · have h' : y < 0 := lt_of_not_ge h
    have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h'] with z hz
      exact Real.smoothTransition.zero_of_nonpos hz.le
    rw [this.deriv_eq, deriv_const]
  · have h' : 1 < y := lt_of_not_ge h
    have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h'] with z hz
      exact Real.smoothTransition.one_of_one_le hz.le
    rw [this.deriv_eq, deriv_const]

/-- The total rate of change of the mass below the threshold. -/
private theorem mass_rate {f g : ℝ → ℝ} {θ Vr c τ D Qa Qb : ℝ} (hτ : 0 < τ) (hreset : Vr < θ)
    (hfi : IntegrableOn f (Iio θ)) (hvfi : IntegrableOn (fun v => v * f v) (Iio θ))
    (hgi : IntegrableOn g (Iio θ)) (hbal : Balance f g θ Vr c τ D Qa Qb) :
    (∫ v in Iio θ, g v) = Qa - Qb := by
  set s := Real.smoothTransition with hs
  have hsd : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff (n := ⊤)
  have hz : ∀ x : ℝ, x ≤ 0 → s x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos hx
  have ho : ∀ x : ℝ, 1 ≤ x → s x = 1 := fun x hx => Real.smoothTransition.one_of_one_le hx
  have hnn : ∀ x : ℝ, 0 ≤ s x := Real.smoothTransition.nonneg
  have hl1 : ∀ x : ℝ, s x ≤ 1 := Real.smoothTransition.le_one
  have hs1 : ∀ y, y ∉ Icc (0 : ℝ) 1 → deriv s y = 0 := smoothTransition_off_Icc
  have hs2 : ∀ y, y ∉ Icc (0 : ℝ) 1 → deriv (deriv s) y = 0 := fun y hy =>
    deriv_eq_zero_off_Icc hs1 hy
  have hcs1 : HasCompactSupport (deriv s) := HasCompactSupport.intro isCompact_Icc hs1
  obtain ⟨C1, hC1⟩ := (hsd.continuous_deriv (by simp)).bounded_above_of_compact_support hcs1
  obtain ⟨C2, hC2⟩ := ((contDiff_deriv_of_smooth hsd).continuous_deriv
    (by simp)).bounded_above_of_compact_support hcs1.deriv
  have hC1n : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC2n : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  -- the cutoffs
  let φ : ℕ → ℝ → ℝ := fun n x => s (x + (n + 1)) * s (θ + 2 - x)
  have hφd : ∀ n, ContDiff ℝ ∞ (φ n) := fun n =>
    (hsd.comp (contDiff_id.add contDiff_const)).mul (hsd.comp (contDiff_const.sub contDiff_id))
  have hφc : ∀ n, HasCompactSupport (φ n) := fun n => by
    refine HasCompactSupport.intro (isCompact_Icc (a := -((n : ℝ) + 1)) (b := θ + 2)) ?_
    intro x hx
    rcases not_and_or.1 hx with h | h
    · simp only [φ]
      rw [hz _ (by linarith [lt_of_not_ge h]), zero_mul]
    · simp only [φ]
      rw [hz (θ + 2 - x) (by linarith [lt_of_not_ge h]),
        mul_zero]
  have hφeq : ∀ n, ∀ x, x < θ → φ n x = s (x + (n + 1)) := fun n x hx => by
    simp only [φ]; rw [ho (θ + 2 - x) (by linarith),
      mul_one]
  have hφev : ∀ n, ∀ x, x < θ → φ n =ᶠ[𝓝 x] fun y => s (y + (n + 1)) := fun n x hx => by
    filter_upwards [Iio_mem_nhds hx] with y hy using hφeq n y hy
  have hd1 : ∀ n, ∀ x, x < θ → deriv (φ n) x = deriv s (x + (n + 1)) := fun n x hx => by
    rw [(hφev n x hx).deriv_eq, deriv_comp_add_const]
  have hd2 : ∀ n, ∀ x, x < θ → deriv (deriv (φ n)) x = deriv (deriv s) (x + (n + 1)) :=
    fun n x hx => by
      have : deriv (φ n) =ᶠ[𝓝 x] fun y => deriv s (y + (n + 1)) := by
        filter_upwards [Iio_mem_nhds hx] with y hy using hd1 n y hy
      rw [this.deriv_eq, deriv_comp_add_const]
  -- the balance for each cutoff, rewritten on `Iio θ`
  have hB : ∀ n : ℕ, (∫ v in Iio θ, g v * s (v + (n + 1))) =
      (∫ v in Iio θ, f v * ((c - v) / τ * deriv s (v + (n + 1)) +
        D * deriv (deriv s) (v + (n + 1)))) + Qa * φ n Vr - Qb * φ n θ := fun n => by
    have h := hbal (φ n) (hφd n) (hφc n)
    have e1 : (∫ v in Iio θ, g v * φ n v) = ∫ v in Iio θ, g v * s (v + (n + 1)) :=
      setIntegral_congr_fun measurableSet_Iio (fun v (hv : v ∈ Iio θ) => by
        simp only [hφeq n v hv])
    have e2 : (∫ v in Iio θ, f v * ((c - v) / τ * deriv (φ n) v + D * deriv (deriv (φ n)) v)) =
        ∫ v in Iio θ, f v * ((c - v) / τ * deriv s (v + (n + 1)) +
          D * deriv (deriv s) (v + (n + 1))) :=
      setIntegral_congr_fun measurableSet_Iio (fun v (hv : v ∈ Iio θ) => by
        simp only [hd1 n v hv, hd2 n v hv])
    rwa [e1, e2] at h
  -- limits
  have hlimA : Tendsto (fun n : ℕ => ∫ v in Iio θ, g v * s (v + (n + 1))) atTop
      (𝓝 (∫ v in Iio θ, g v)) := by
    apply tendsto_integral_of_dominated_convergence (fun v => ‖g v‖)
    · intro n
      exact hgi.aestronglyMeasurable.mul
        ((hsd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    · exact hgi.norm
    · intro n
      refine Eventually.of_forall (fun v => ?_)
      rw [norm_mul]
      have h0 := hnn (v + (n + 1))
      have h1 := hl1 (v + (n + 1))
      rw [Real.norm_eq_abs (s _), abs_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    · refine Eventually.of_forall (fun v => ?_)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⌈-v⌉₊)] with n hn
      have : (1 : ℝ) ≤ v + (n + 1) := by
        have := Nat.le_ceil (-v); have h' : (⌈-v⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [ho _ this, mul_one]
  have hlimB : Tendsto (fun n : ℕ => ∫ v in Iio θ, f v * ((c - v) / τ * deriv s (v + (n + 1)) +
      D * deriv (deriv s) (v + (n + 1)))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ v in Iio θ, (0 : ℝ) := by simp
    rw [h0]
    apply tendsto_integral_of_dominated_convergence
      (fun v => (|c| * C1 / τ + |D| * C2) * ‖f v‖ + C1 / τ * ‖v * f v‖)
    · intro n
      refine hfi.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      exact ((continuous_const.sub continuous_id).div_const τ).mul
          ((hsd.continuous_deriv (by simp)).comp (continuous_id.add continuous_const)) |>.add
        (continuous_const.mul (((contDiff_deriv_of_smooth hsd).continuous_deriv (by simp)).comp
          (continuous_id.add continuous_const)))
    · exact (hfi.norm.const_mul _).add (hvfi.norm.const_mul _)
    · intro n
      refine Eventually.of_forall (fun v => ?_)
      have b1 := hC1 (v + (n + 1))
      have b2 := hC2 (v + (n + 1))
      rw [Real.norm_eq_abs] at b1 b2
      simp only [Real.norm_eq_abs, abs_mul]
      have hτa : |τ| = τ := abs_of_pos hτ
      have e1 : |(c - v) / τ * deriv s (v + (n + 1)) + D * deriv (deriv s) (v + (n + 1))| ≤
          (|c| + |v|) / τ * C1 + |D| * C2 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_div, hτa]
          apply mul_le_mul _ b1 (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right ((abs_sub _ _)) hτ.le
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
      calc |f v| * |(c - v) / τ * deriv s (v + (n + 1)) + D * deriv (deriv s) (v + (n + 1))|
          ≤ |f v| * ((|c| + |v|) / τ * C1 + |D| * C2) :=
            mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
        _ = (|c| * C1 / τ + |D| * C2) * |f v| + C1 / τ * (|v| * |f v|) := by ring
    · refine Eventually.of_forall (fun v => ?_)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⌈-v⌉₊ + 1)] with n hn
      have hv : v + (n + 1) ∉ Icc (0 : ℝ) 1 := by
        have := Nat.le_ceil (-v)
        have h' : ((⌈-v⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
        push_cast at h'
        intro hh; linarith [hh.2]
      rw [hs1 _ hv, hs2 _ hv]; ring
  -- eventually the cutoffs equal one at `Vr` and at `θ`
  have hev : ∀ᶠ n : ℕ in atTop, φ n Vr = 1 ∧ φ n θ = 1 := by
    filter_upwards [eventually_ge_atTop (⌈-Vr⌉₊ + ⌈-θ⌉₊)] with n hn
    have h1 := Nat.le_ceil (-Vr)
    have h2 := Nat.le_ceil (-θ)
    have h' : ((⌈-Vr⌉₊ + ⌈-θ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h'
    have hc1 : (0 : ℝ) ≤ ⌈-Vr⌉₊ := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ ⌈-θ⌉₊ := Nat.cast_nonneg _
    simp only [φ]
    constructor
    · rw [ho _ (by linarith),
        ho _ (by linarith), mul_one]
    · rw [ho _ (by linarith),
        ho _ (by linarith), mul_one]
  have hlimC : Tendsto (fun n : ℕ => ∫ v in Iio θ, g v * s (v + (n + 1))) atTop
      (𝓝 (0 + Qa * 1 - Qb * 1)) := by
    refine ((hlimB.add tendsto_const_nhds).sub tendsto_const_nhds).congr' ?_
    filter_upwards [hev] with n hn
    rw [hB n, hn.1, hn.2]
  have := tendsto_nhds_unique hlimA hlimC
  rw [this]; ring

private lemma integral_eq_zero_of_eq_zero_below {g : ℝ → ℝ} {a b θ : ℝ} (hbθ : b ≤ θ) (haθ : a ≤ θ)
    (hg0 : ∀ v, v < θ → g v = 0) : ∫ u in a..b, g u = 0 := by
  rw [intervalIntegral.integral_congr_uIoo (g := fun _ => (0 : ℝ)) (fun x hx => by
    simp only
    apply hg0
    rcases le_total a b with h | h
    · rw [uIoo_of_le h] at hx; exact lt_of_lt_of_le hx.2 hbθ
    · rw [uIoo_of_ge h] at hx; exact lt_of_lt_of_le hx.2 haθ)]
  simp

private lemma bump_support_eq_zero {x₀ : ℝ} (β : ContDiffBump x₀) {x : ℝ} (hx : β.rOut ≤ |x - x₀|) :
    β x = 0 := by
  have : x ∉ support β := by
    rw [β.support_eq, Metric.mem_ball, Real.dist_eq, not_lt]; exact hx
  simpa using this

/-- For a stationary density, the negative flux is `-q` between reset and threshold and `0`
below the reset. -/
private theorem flux_constants {f g : ℝ → ℝ} {θ Vr c τ D q : ℝ} (hD : 0 < D) (hreset : Vr < θ)
    (hfc : ContinuousOn f (Iic θ)) (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr}))
    (hg : ContinuousOn g (Iio θ)) (hgi : IntegrableOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ D q q) (hg0 : ∀ v, v < θ → g v = 0) :
    (∀ w ∈ Ioo Vr θ, negFlux f c τ D w = -q) ∧ (∀ w, w < Vr → negFlux f c τ D w = 0) := by
  set a := (Vr + θ) / 2 with ha
  have hVra : Vr < a := by linarith
  have haθ : a < θ := by linarith
  have hC2 : ∀ w ∈ Ioo Vr θ, negFlux f c τ D w = negFlux f c τ D a := fun w hw => by
    rw [negFlux_eq_add_integral hf hg hbal ordConnected_Ioo
      (fun x (hx : x ∈ Ioo Vr θ) => ⟨hx.2, ne_of_gt hx.1⟩) ⟨hVra, haθ⟩ hw,
      integral_eq_zero_of_eq_zero_below hw.2.le haθ.le hg0, add_zero]
  obtain ⟨hfθ, hder⟩ := threshold hD hreset hfc hf hg hgi hbal
  have hder2 := left_deriv_at_threshold hD.ne' hfc hf hg hgi hbal hVra haθ
  have htnf : tnf f g c τ D a θ = negFlux f c τ D a := by
    unfold tnf; rw [integral_eq_zero_of_eq_zero_below le_rfl haθ.le hg0, add_zero]
  rw [htnf, hfθ, mul_zero, sub_zero] at hder2
  have huniq := (uniqueDiffWithinAt_Iic θ).eq_deriv _ hder hder2
  have hKa : negFlux f c τ D a = -q := by
    field_simp at huniq; linarith
  refine ⟨fun w hw => (hC2 w hw).trans hKa, ?_⟩
  -- below the reset
  set b := Vr - 1 with hb
  have hC1 : ∀ w, w < Vr → negFlux f c τ D w = negFlux f c τ D b := fun w hw => by
    rw [negFlux_eq_add_integral hf hg hbal ordConnected_Iio
      (fun x (hx : x ∈ Iio Vr) => ⟨lt_trans hx hreset, ne_of_lt hx⟩)
      (show b ∈ Iio Vr by simp [hb]) (show w ∈ Iio Vr from hw),
      integral_eq_zero_of_eq_zero_below (hw.le.trans hreset.le)
        ((show b ≤ Vr by linarith).trans hreset.le) hg0, add_zero]
  set ρ := (θ - Vr) / 2 with hρ
  have hρpos : 0 < ρ := by linarith
  let β : ContDiffBump Vr := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  have hβr : β.rOut = ρ := rfl
  have hβd : ContDiff ℝ ∞ β := β.contDiff
  have hβc : HasCompactSupport β := β.hasCompactSupport
  have hβs : tsupport β ⊆ Iio θ := by
    rw [β.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hβr] at hx
    change x < θ; linarith [hx.2]
  have hβVr : β Vr = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    change (0 : ℝ) ≤ ρ / 2; linarith))
  have hβa : β (Vr - ρ) = 0 := bump_support_eq_zero β (by rw [hβr]; simp [abs_of_pos hρpos])
  have hβb : β (Vr + ρ) = 0 := bump_support_eq_zero β (by rw [hβr]; simp [abs_of_pos hρpos])
  obtain ⟨hJi, hJ⟩ := weak_flux hD.ne' hreset hfc hf hg hbal hβd hβc hβs
  have hL : (∫ v in Iio θ, g v * β v) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iio (g := fun _ => (0 : ℝ))
      (fun v (hv : v ∈ Iio θ) => by simp [hg0 v hv])]
    simp
  rw [hL, hβVr, mul_one] at hJ
  have hab : Vr - ρ ≤ Vr + ρ := by linarith
  have hbθ : Vr + ρ < θ := by linarith
  have hout : ∀ x, x ∉ Icc (Vr - ρ) (Vr + ρ) → x ∉ tsupport β := fun x hx h' => by
    rw [β.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le, hβr] at h'
    exact hx ⟨by linarith [h'.1], by linarith [h'.2]⟩
  rw [setIntegral_Iio_eq_interval hab hbθ (fun x hx => by
    simp [deriv_eq_zero_of_not_mem_tsupport (hout x hx)])] at hJ
  have hII : ∀ x y, Vr - ρ ≤ x → x ≤ y → y ≤ Vr + ρ →
      IntervalIntegrable (fun v => ((c - v) / τ * f v - D * deriv f v) * deriv β v) volume x y :=
    fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
      (hJi.mono_set (fun w hw => lt_of_le_of_lt hw.2 (hy.trans_lt hbθ)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hII (Vr - ρ) Vr le_rfl (by linarith) (by linarith))
    (hII Vr (Vr + ρ) (by linarith) (by linarith) le_rfl)] at hJ
  have hcdβ : Continuous (deriv β) := hβd.continuous_deriv (by simp)
  have hdβ : ∀ x, DifferentiableAt ℝ β x := fun x => (hβd.differentiable (by simp)) x
  have e1 : (∫ v in (Vr - ρ)..Vr, ((c - v) / τ * f v - D * deriv f v) * deriv β v) =
      -negFlux f c τ D b * (β Vr - β (Vr - ρ)) := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun v => -negFlux f c τ D b * deriv β v)
      (fun v hv => by
        rw [uIoo_of_le (by linarith)] at hv
        simp only
        rw [← hC1 v hv.2]; unfold negFlux; ring),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hdβ x) (hcdβ.intervalIntegrable _ _)]
  have e2 : (∫ v in Vr..(Vr + ρ), ((c - v) / τ * f v - D * deriv f v) * deriv β v) =
      q * (β (Vr + ρ) - β Vr) := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun v => q * deriv β v)
      (fun v hv => by
        rw [uIoo_of_le (by linarith)] at hv
        simp only
        have h1 : negFlux f c τ D v = -q := (hC2 v ⟨hv.1, by linarith [hv.2]⟩).trans hKa
        unfold negFlux at h1
        have h2 : (c - v) / τ * f v = -((v - c) / τ * f v) := by ring
        have : (c - v) / τ * f v - D * deriv f v = q := by linarith
        rw [this]),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hdβ x) (hcdβ.intervalIntegrable _ _)]
  rw [e1, e2, hβVr, hβa, hβb] at hJ
  intro w hw
  rw [hC1 w hw]
  linarith

/-- The stationary density is the Heaviside-integral profile. -/
private theorem stationary_solution {f g : ℝ → ℝ} {θ Vr c τ σ q : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hreset : Vr < θ) (hfc : ContinuousOn f (Iic θ)) (hf : ContDiffOn ℝ 2 f (Iio θ \ {Vr}))
    (hg : ContinuousOn g (Iio θ)) (hgi : IntegrableOn g (Iio θ))
    (hbal : Balance f g θ Vr c τ (σ ^ 2 / (2 * τ)) q q) (hg0 : ∀ v, v < θ → g v = 0) :
    ∀ v, v < θ → f v = (2 * q * τ / σ) * Real.exp (-((v - c) ^ 2) / σ ^ 2) *
      ∫ u in ((v - c) / σ)..((θ - c) / σ),
        (Ici ((Vr - c) / σ)).indicator (fun _ => (1 : ℝ)) u * Real.exp (u ^ 2) := by
  set D := σ ^ 2 / (2 * τ) with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨hK2, hK1⟩ := flux_constants hD hreset hfc hf hg hgi hbal hg0
  have hfθ : f θ = 0 := (threshold hD hreset hfc hf hg hgi hbal).1
  have hUo : IsOpen (Iio θ \ {Vr}) := isOpen_Iio.sdiff isClosed_singleton
  set E : ℝ → ℝ := fun w => Real.exp ((w - c) ^ 2 / σ ^ 2) with hE
  have hEc : Continuous E := by
    simp only [hE]; fun_prop
  have hEpos : ∀ w, 0 < E w := fun w => Real.exp_pos _
  have hEd : ∀ w, HasDerivAt E (E w * (2 * (w - c) / σ ^ 2)) w := fun w => by
    have h1 : HasDerivAt (fun w : ℝ => (w - c) ^ 2 / σ ^ 2) (2 * (w - c) / σ ^ 2) w := by
      have := ((hasDerivAt_id w).sub_const c).pow 2
      simpa [mul_comm] using this.div_const (σ ^ 2)
    exact (Real.hasDerivAt_exp _).comp w h1
  have hfE : ∀ w ∈ Iio θ \ {Vr},
      HasDerivAt (fun w => f w * E w) (E w / D * negFlux f c τ D w) w := fun w hw => by
    have h1 : HasDerivAt f (deriv f w) w :=
      ((hf.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hw)).hasDerivAt
    convert h1.mul (hEd w) using 1
    unfold negFlux
    rw [hDdef]
    field_simp
  -- between the reset and the threshold
  set R : ℝ → ℝ := fun w => f w * E w + q / D * ∫ u in θ..w, E u with hR
  have hRc : ContinuousOn R (Icc Vr θ) := by
    have h1 : ContinuousOn f (Icc Vr θ) := hfc.mono (fun w hw => hw.2)
    exact (h1.mul hEc.continuousOn).add (continuousOn_const.mul
      (intervalIntegral.continuous_primitive (fun a b => hEc.intervalIntegrable a b)
        θ).continuousOn)
  have hRd : ∀ w ∈ Ioo Vr θ, HasDerivAt R 0 w := fun w hw => by
    have h1 := hfE w ⟨hw.2, ne_of_gt hw.1⟩
    have h2 := (hEc.integral_hasStrictDerivAt θ w).hasDerivAt
    convert h1.add (h2.const_mul (q / D)) using 1
    rw [hK2 w hw]; field_simp; ring
  have hRθ : R θ = 0 := by simp [hR, hfθ]
  have hR0 : ∀ w ∈ Ioo Vr θ, R w = 0 := fun w hw => by
    have := constant_of_has_deriv_right_zero (hRc.mono (Icc_subset_Icc hw.1.le le_rfl))
      (fun y hy => (hRd y ⟨lt_of_lt_of_le hw.1 hy.1, hy.2⟩).hasDerivWithinAt) θ
      ⟨hw.2.le, le_rfl⟩
    rw [← this, hRθ]
  have hRVr : R Vr = 0 := by
    have := left_nhdsWithin_Ioo_neBot hreset
    have ht : Tendsto R (𝓝[Ioo Vr θ] Vr) (𝓝 (R Vr)) :=
      ((hRc Vr ⟨le_rfl, hreset.le⟩).mono Ioo_subset_Icc_self)
    have ht0 : Tendsto R (𝓝[Ioo Vr θ] Vr) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw using (hR0 w hw).symm
    exact tendsto_nhds_unique ht ht0
  -- below the reset
  have hS : ∀ w, w < Vr → f w * E w = f Vr * E Vr := fun w hw => by
    have hc : ContinuousOn (fun w => f w * E w) (Icc w Vr) :=
      (hfc.mono (fun y (hy : y ∈ Icc w Vr) => hy.2.trans hreset.le)).mul hEc.continuousOn
    have := constant_of_has_deriv_right_zero hc (fun y (hy : y ∈ Ico w Vr) => by
      have h1 := hfE y ⟨lt_trans hy.2 hreset, ne_of_lt hy.2⟩
      rw [hK1 y hy.2, mul_zero] at h1
      exact h1.hasDerivWithinAt) Vr ⟨hw.le, le_rfl⟩
    exact this.symm
  -- the profile with the indicator
  have hprof : ∀ v, v < θ → f v * E v =
      q / D * ∫ w in v..θ, (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w := by
    intro v hv
    rcases le_or_gt Vr v with hVv | hVv
    · have hRv : R v = 0 := by
        rcases eq_or_lt_of_le hVv with h | h
        · rw [← h]; exact hRVr
        · exact hR0 v ⟨h, hv⟩
      have hint : (∫ w in v..θ, (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w) =
          ∫ w in v..θ, E w := by
        apply intervalIntegral.integral_congr_uIoo
        intro w hw
        rw [uIoo_of_le hv.le] at hw
        simp [indicator_of_mem (show w ∈ Ici Vr from le_trans hVv hw.1.le)]
      rw [hint, intervalIntegral.integral_symm]
      simp only [hR] at hRv
      linarith
    · have hint : (∫ w in v..θ, (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w) =
          ∫ w in Vr..θ, E w := by
        have i1 : IntervalIntegrable (fun w => (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w)
            volume v Vr := by
          apply (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo
          intro w hw; rw [uIoo_of_le hVv.le] at hw
          simp [indicator_of_notMem (show w ∉ Ici Vr from not_le.2 hw.2)]
        have i2 : IntervalIntegrable (fun w => (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w)
            volume Vr θ := by
          apply (hEc.intervalIntegrable Vr θ).congr_uIoo
          intro w hw; rw [uIoo_of_le hreset.le] at hw
          simp [indicator_of_mem (show w ∈ Ici Vr from hw.1.le)]
        rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
        have e1 : (∫ w in v..Vr, (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w) = 0 := by
          rw [intervalIntegral.integral_congr_uIoo (g := fun _ => (0 : ℝ)) (fun w hw => by
            rw [uIoo_of_le hVv.le] at hw
            simp [indicator_of_notMem (show w ∉ Ici Vr from not_le.2 hw.2)])]
          simp
        have e2 : (∫ w in Vr..θ, (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w) =
            ∫ w in Vr..θ, E w := by
          apply intervalIntegral.integral_congr_uIoo
          intro w hw; rw [uIoo_of_le hreset.le] at hw
          simp [indicator_of_mem (show w ∈ Ici Vr from hw.1.le)]
        rw [e1, e2, zero_add]
      rw [hint, hS v hVv]
      simp only [hR] at hRVr
      rw [intervalIntegral.integral_symm Vr θ] at hRVr
      linarith
  -- change of variables
  intro v hv
  have hcov : (∫ w in v..θ, (Ici Vr).indicator (fun _ => (1 : ℝ)) w * E w) =
      σ * ∫ u in ((v - c) / σ)..((θ - c) / σ),
        (Ici ((Vr - c) / σ)).indicator (fun _ => (1 : ℝ)) u * Real.exp (u ^ 2) := by
    have h1 := intervalIntegral.integral_comp_div_sub
      (f := fun u => (Ici ((Vr - c) / σ)).indicator (fun _ => (1 : ℝ)) u * Real.exp (u ^ 2))
      (a := v) (b := θ) hσ.ne' (c / σ)
    have hb1 : v / σ - c / σ = (v - c) / σ := by ring
    have hb2 : θ / σ - c / σ = (θ - c) / σ := by ring
    rw [hb1, hb2, smul_eq_mul] at h1
    rw [← h1]
    congr 1; ext w
    have hw : w / σ - c / σ = (w - c) / σ := by ring
    rw [hw]
    congr 1
    · by_cases h : Vr ≤ w
      · rw [indicator_of_mem (show w ∈ Ici Vr from h), indicator_of_mem]
        change (Vr - c) / σ ≤ (w - c) / σ
        exact div_le_div_of_nonneg_right (by linarith) hσ.le
      · rw [indicator_of_notMem (show w ∉ Ici Vr from h), indicator_of_notMem]
        change ¬ (Vr - c) / σ ≤ (w - c) / σ
        rw [not_le]; exact div_lt_div_of_pos_right (by linarith [not_le.1 h]) hσ
    · simp only [hE]; congr 1; field_simp
  have h := hprof v hv
  rw [hcov] at h
  have hEv : E v * Real.exp (-((v - c) ^ 2) / σ ^ 2) = 1 := by
    simp only [hE]; rw [← Real.exp_add]; rw [neg_div, add_neg_cancel, Real.exp_zero]
  have hfv : f v = f v * E v * Real.exp (-((v - c) ^ 2) / σ ^ 2) := by
    rw [mul_assoc, hEv, mul_one]
  rw [hfv, h, hDdef]
  field_simp


private lemma pderiv_comp_zero (h : ℝ → ℝ) (y : Fin 1 → ℝ) :
    pderiv 0 (fun x : Fin 1 → ℝ => h (x 0)) y = deriv h (y 0) := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have he : (fun x : Fin 1 → ℝ => h (x 0)) = h ∘ e := by ext x; rfl
  unfold pderiv
  rw [he, e.comp_right_fderiv]
  simp [e]

private lemma extendDensity_eventuallyEq {θ v : ℝ} {p : ℝ → ℝ} (hv : v < θ) :
    extendDensity θ p =ᶠ[𝓝 v] p := by
  filter_upwards [Iio_mem_nhds hv] with w hw
  simp [extendDensity, (show w < θ from hw).le]

private lemma extendDensity_of_le {θ v : ℝ} {p : ℝ → ℝ} (hv : v ≤ θ) :
    extendDensity θ p v = p v := by
  simp [extendDensity, hv]

private lemma extendDensity_hasDerivAt {θ : ℝ} {p : ℝ → ℝ}
    (hp : DifferentiableWithinAt ℝ p (Iic θ) θ) :
    HasDerivAt (extendDensity θ p) (derivWithin p (Iic θ) θ) θ := by
  have h1 : HasDerivWithinAt (extendDensity θ p) (derivWithin p (Iic θ) θ) (Iic θ) θ :=
    hp.hasDerivWithinAt.congr (fun w hw => extendDensity_of_le hw) (extendDensity_of_le le_rfl)
  have h2 : HasDerivWithinAt (extendDensity θ p) (derivWithin p (Iic θ) θ) (Ici θ) θ := by
    have hl : HasDerivAt (fun w => p θ + (w - θ) * derivWithin p (Iic θ) θ)
        (derivWithin p (Iic θ) θ) θ := by
      simpa using (((hasDerivAt_id θ).sub_const θ).mul_const (derivWithin p (Iic θ) θ)).const_add
        (p θ)
    refine hl.hasDerivWithinAt.congr (fun w (hw : θ ≤ w) => ?_) (by simp [extendDensity])
    rcases eq_or_lt_of_le hw with h | h
    · subst h; simp [extendDensity]
    · simp [extendDensity, not_le.2 h]
  have := h1.union h2
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
  exact this

private lemma populationFlux_eq (τ VL θ μ σ : ℝ) (p : ℝ → ℝ) (v : ℝ) :
    populationFlux τ VL θ μ σ p v =
      (VL + μ - v) / τ * extendDensity θ p v - σ ^ 2 / (2 * τ) * deriv (extendDensity θ p) v := by
  unfold populationFlux flux
  rw [pderiv_comp_zero (extendDensity θ p)]
  simp [ouDrift]

private lemma fokkerPlanckOp_eq (D τ VL θ μ : ℝ) (p : ℝ → ℝ) (v : ℝ) :
    fokkerPlanckOp D (ouDrift τ VL μ) (fun x => extendDensity θ p (x 0)) (fun _ => v) =
      -deriv (fun w => (VL + μ - w) / τ * extendDensity θ p w -
        D * deriv (extendDensity θ p) w) v := by
  unfold fokkerPlanckOp divergence
  have hfl : (fun y : Fin 1 → ℝ => flux D (ouDrift τ VL μ) (fun x => extendDensity θ p (x 0)) y 0) =
      fun y => (fun w => (VL + μ - w) / τ * extendDensity θ p w -
        D * deriv (extendDensity θ p) w) (y 0) := by
    ext y
    unfold flux
    rw [pderiv_comp_zero (extendDensity θ p)]
    simp [ouDrift]
  simp only [Fin.sum_univ_one]
  have key := pderiv_comp_zero (fun w => (VL + μ - w) / τ * extendDensity θ p w -
    D * deriv (extendDensity θ p) w) (fun _ => v)
  rw [hfl]
  exact congrArg Neg.neg key

/-- **Population Fokker–Planck equation from the weak balance.** Let `p(v, t)` be the
membrane-potential density of non-refractory neurons below the threshold `θ`, with time
derivative `pt`, and suppose it satisfies the weak forward balance `hbalance` for the
Ornstein–Uhlenbeck generator with drift `(V_L + μ(t) - v) / τ` and diffusion coefficient
`σ(t)² / (2τ)`: against every smooth compactly supported test function, mass leaves at the
threshold at rate `Q(t)` and returns at the reset `V_r < θ` at rate `Q(t - t_ref)`. Assume also
`τ > 0`, `t_ref ≥ 0`, `σ(t) > 0`, a continuous nonnegative rate on `[-t_ref, ∞)`, continuity of `p`
up to `θ` with a left derivative there, `C²` regularity of `p` on `(-∞, θ)` away from `V_r`,
continuity of `pt`, the time derivatives of `p` and of its mass, integrability of `p`, `v p` and
`pt` on `(-∞, θ)`, and the initial normalization `hnorm`. Then, for every `t ≥ 0`:

1. away from the reset, `pt` is the Fokker–Planck operator applied to `p`, extended past `θ` by
   `extendDensity`, and equals `σ²/(2τ) ∂²_v p + ∂_v ((v - V_L - μ)/τ p)`;
2. away from the reset, the flux `populationFlux` is `-(v - V_L - μ)/τ p - σ²/(2τ) ∂_v p`;
3. for test functions supported below `θ`, the flux times the test function's derivative is
   integrable and `∫ pt φ = ∫ J φ' + Q(t - t_ref) φ(V_r)`;
4. `p(θ, t) = 0`, and `Q(t)` is the flux through `θ` and equals `-σ²/(2τ)` times the left
   derivative of `p` at `θ`;
5. the active mass `∫ p` plus the refractory mass `∫_{t - t_ref}^{t} Q` is one;
6. if `μ`, `σ > 0` and `Q` are constant (`μ₀`, `σ₀` and `q`) and `p` does not depend on time, then
   `p` is `stationaryProfile` below `θ`.

The sources state the Fokker–Planck equation with these boundary conditions and the stationary
solution for the leaky integrate-and-fire population. For conservation they state the stationary
normalization with refractory mass `Q t_ref` (Deco et al., Eq. 30) and the time-dependent
normalization without a refractory period (Brunel and Hakim, Eq. 3.9). The time-dependent form with
refractory mass in conclusion 5, and the derivation of all six conclusions from the weak balance
under the hypotheses above, are derived here.

Source: G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston,
"The dynamic brain: from spiking neurons to neural masses and cortical fields",
PLoS Computational Biology 4(8) (2008), e1000092, "Mean-Field Models",
https://doi.org/10.1371/journal.pcbi.1000092;
N. Brunel and V. Hakim, "Fast global oscillations in networks of integrate-and-fire
neurons with low firing rates", Neural Computation 11 (1999), 1621–1671,
https://doi.org/10.1162/089976699300016179. -/
public theorem lif_fokkerPlanck_of_balance
    (τ VL θ Vr tref : ℝ)
    (hτ : 0 < τ) (hreset : Vr < θ) (href : 0 ≤ tref)
    (μ σ Q : ℝ → ℝ) (p pt : ℝ → ℝ → ℝ)
    (hσ : ∀ t : ℝ, 0 ≤ t → 0 < σ t)
    (hQ : ContinuousOn Q (Ici (-tref)) ∧ ∀ t ∈ Ici (-tref), 0 ≤ Q t)
    (hp : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun v => p v t) (Iic θ) ∧
      ContDiffOn ℝ 2 (fun v => p v t) (Iio θ \ {Vr}) ∧
      DifferentiableWithinAt ℝ (fun v => p v t) (Iic θ) θ ∧
      ContinuousOn (fun v => pt v t) (Iio θ) ∧
      ∀ v ∈ Iio θ, 0 ≤ p v t)
    (htime : ∀ (v t : ℝ), v < θ → 0 ≤ t →
      HasDerivWithinAt (fun s => p v s) (pt v t) (Ici 0) t)
    (hint : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun v => p v t) (Iio θ) ∧
      IntegrableOn (fun v => v * p v t) (Iio θ) ∧
      IntegrableOn (fun v => pt v t) (Iio θ))
    (hmassDiff : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s)
        (∫ v in Iio θ, pt v t) (Ici 0) t)
    (hbalance : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ, p v t *
          ((VL + μ t - v) / τ * deriv φ v +
            (σ t ^ 2 / (2 * τ)) * deriv (deriv φ) v)) +
          Q (t - tref) * φ Vr - Q t * φ θ)
    (hnorm : (∫ v in Iio θ, p v 0) + (∫ u in (-tref)..0, Q u) = 1) :
    (∀ (t v : ℝ), 0 ≤ t → v < θ → v ≠ Vr →
      pt v t = MathlibExt.Probability.FokkerPlanck.fokkerPlanckOp
        (σ t ^ 2 / (2 * τ)) (ouDrift τ VL (μ t))
        (fun x => extendDensity θ (fun w => p w t) (x 0)) (fun _ => v) ∧
      pt v t = (σ t ^ 2 / (2 * τ)) * deriv (deriv (fun w => p w t)) v +
        deriv (fun w => ((w - VL - μ t) / τ) * p w t) v) ∧
    (∀ (t v : ℝ), 0 ≤ t → v < θ → v ≠ Vr →
      populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v =
        -((v - VL - μ t) / τ) * p v t -
          (σ t ^ 2 / (2 * τ)) * deriv (fun w => p w t) v) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Iio θ →
      IntegrableOn (fun v =>
        populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v * deriv φ v) (Iio θ) ∧
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ,
          populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v * deriv φ v) +
            Q (t - tref) * φ Vr) ∧
    (∀ (t : ℝ), 0 ≤ t →
      p θ t = 0 ∧
      Q t = populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) θ ∧
      Q t = -(σ t ^ 2 / (2 * τ)) * derivWithin (fun v => p v t) (Iic θ) θ) ∧
    (∀ (t : ℝ), 0 ≤ t →
      (∫ v in Iio θ, p v t) + (∫ u in (t - tref)..t, Q u) = 1) ∧
    (∀ (μ₀ σ₀ q : ℝ), 0 < σ₀ →
      (∀ t : ℝ, 0 ≤ t → μ t = μ₀ ∧ σ t = σ₀ ∧ Q t = q) →
      (∀ (v t : ℝ), v ≤ θ → 0 ≤ t → p v t = p v 0) →
      ∀ v : ℝ, v < θ → p v 0 = stationaryProfile τ VL θ Vr μ₀ σ₀ q v) := by
  have hD : ∀ t, 0 ≤ t → 0 < σ t ^ 2 / (2 * τ) := fun t ht => by
    have := hσ t ht; positivity
  have hbal : ∀ t, 0 ≤ t → Balance (fun v => p v t) (fun v => pt v t) θ Vr (VL + μ t) τ
      (σ t ^ 2 / (2 * τ)) (Q (t - tref)) (Q t) := fun t ht φ hφ hφc => hbalance t ht φ hφ hφc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the pointwise equation away from the reset
    intro t v ht hv hvr
    obtain ⟨hfc, hf2, hfθ, hgc, -⟩ := hp t ht
    have hK := negFlux_hasDerivAt hf2 hgc (hbal t ht) ⟨hv, hvr⟩
    refine ⟨?_, ?_⟩
    · rw [fokkerPlanckOp_eq]
      have hev : (fun w => (VL + μ t - w) / τ * extendDensity θ (fun w => p w t) w -
          σ t ^ 2 / (2 * τ) * deriv (extendDensity θ (fun w => p w t)) w) =ᶠ[𝓝 v]
          fun w => -negFlux (fun w => p w t) (VL + μ t) τ (σ t ^ 2 / (2 * τ)) w := by
        filter_upwards [Iio_mem_nhds hv] with w hw
        rw [extendDensity_of_le (show w ≤ θ from (show w < θ from hw).le),
          (extendDensity_eventuallyEq (show w < θ from hw)).deriv_eq]
        unfold negFlux; ring
      have hK' : HasDerivAt (fun w => -negFlux (fun w => p w t) (VL + μ t) τ (σ t ^ 2 / (2 * τ)) w)
          (-pt v t) v := hK.neg
      rw [hev.deriv_eq, hK'.deriv, neg_neg]
    · have hloc := local_pde hf2 hgc (hbal t ht) ⟨hv, hvr⟩
      have hfun : (fun w => ((w - VL - μ t) / τ) * p w t) =
          fun w => (w - (VL + μ t)) / τ * p w t := by
        funext w; ring
      rw [hfun]; exact hloc
  · -- the flux below the threshold
    intro t v ht hv _
    rw [populationFlux_eq, extendDensity_of_le hv.le, (extendDensity_eventuallyEq hv).deriv_eq]
    ring
  · -- the weak flux equation
    intro t ht φ hφ hφc hφs
    obtain ⟨hfc, hf2, -, hgc, -⟩ := hp t ht
    obtain ⟨hI, hE⟩ := weak_flux (hD t ht).ne' hreset hfc hf2 hgc (hbal t ht) hφ hφc hφs
    have heq : EqOn (fun v => populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v * deriv φ v)
        (fun v => ((VL + μ t - v) / τ * p v t - σ t ^ 2 / (2 * τ) * deriv (fun w => p w t) v) *
          deriv φ v) (Iio θ) := fun v hv => by
      simp only
      rw [populationFlux_eq, extendDensity_of_le (show v ≤ θ from (show v < θ from hv).le),
        (extendDensity_eventuallyEq (show v < θ from hv)).deriv_eq]
    refine ⟨hI.congr_fun heq.symm measurableSet_Iio, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Iio heq]
    exact hE
  · -- the threshold conditions
    intro t ht
    obtain ⟨hfc, hf2, hfθ, hgc, -⟩ := hp t ht
    obtain ⟨-, -, hgi⟩ := hint t ht
    obtain ⟨hθ0, hder⟩ := threshold (hD t ht) hreset hfc hf2 hgc hgi (hbal t ht)
    have hdw : derivWithin (fun v => p v t) (Iic θ) θ = -Q t / (σ t ^ 2 / (2 * τ)) :=
      hder.derivWithin (uniqueDiffWithinAt_Iic θ)
    have hDne := (hD t ht).ne'
    have hσne := (hσ t ht).ne'
    have hτne := hτ.ne'
    refine ⟨hθ0, ?_, ?_⟩
    · rw [populationFlux_eq, extendDensity_of_le le_rfl, (extendDensity_hasDerivAt hfθ).deriv,
        hθ0, hdw]
      field_simp
      ring
    · rw [hdw]; field_simp
  · -- conservation of neurons
    intro T hT
    have hQc := hQ.1
    have hQi : ∀ a b, -tref ≤ a → -tref ≤ b → IntervalIntegrable Q volume a b :=
      fun a b ha hb => (hQc.mono (fun x hx => by
        rcases le_total a b with h | h
        · rw [uIcc_of_le h] at hx; exact le_trans ha hx.1
        · rw [uIcc_of_ge h] at hx; exact le_trans hb hx.1)).intervalIntegrable
    obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun u => ∫ x in (-tref)..u, Q x := ⟨_, rfl⟩
    have hPd : ∀ s, -tref ≤ s → HasDerivWithinAt P (Q s) (Ici s) s := fun s hs => by
      rw [hP]
      have hm : StronglyMeasurableAtFilter Q (𝓝[Ioi s] s) :=
        (hQc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici s).filter_mono
          (nhdsWithin_mono _ (fun x (hx : s < x) => show -tref ≤ x by linarith))
      exact intervalIntegral.integral_hasDerivWithinAt_right (hQi _ _ le_rfl hs) hm
        ((hQc s hs).mono (fun x (hx : s < x) => show -tref ≤ x by linarith))
    have hsplit : ∀ s, 0 ≤ s → (∫ u in (s - tref)..s, Q u) = P s - P (s - tref) := fun s hs => by
      rw [hP]
      rw [intervalIntegral.integral_interval_sub_left (hQi _ _ le_rfl (by linarith))
        (hQi _ _ le_rfl (by linarith))]
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
        F = fun s => (∫ v in Iio θ, p v s) + ∫ u in (s - tref)..s, Q u := ⟨_, rfl⟩
    have hFd : ∀ t, 0 ≤ t → HasDerivWithinAt F 0 (Ici t) t := fun t ht => by
      obtain ⟨hfi, hvfi, hgi⟩ := hint t ht
      have hrate := mass_rate hτ hreset hfi hvfi hgi (hbal t ht)
      have hM := (hmassDiff t ht).mono (Ici_subset_Ici.2 ht)
      rw [hrate] at hM
      have h1 := hPd t (by linarith)
      have h2 : HasDerivWithinAt (fun s => P (s - tref)) (Q (t - tref)) (Ici t) t := by
        have hs : HasDerivWithinAt (fun s : ℝ => s - tref) 1 (Ici t) t :=
          ((hasDerivAt_id' t).sub_const tref).hasDerivWithinAt
        have hmap : MapsTo (fun s : ℝ => s - tref) (Ici t) (Ici (t - tref)) := by
          intro x hx
          exact sub_le_sub_right (show t ≤ x from hx) tref
        exact (HasDerivWithinAt.comp (h := fun s : ℝ => s - tref) t (hPd (t - tref) (by linarith))
          hs hmap).congr_deriv (mul_one _)
      have h3 : HasDerivWithinAt (fun s => ∫ u in (s - tref)..s, Q u) (Q t - Q (t - tref))
          (Ici t) t :=
        (h1.sub h2).congr (fun x (hx : x ∈ Ici t) => hsplit x (le_trans ht hx)) (hsplit t ht)
      have := hM.add h3
      rw [hF]
      convert this using 1
      ring
    have hFc : ContinuousOn F (Icc 0 T) := by
      have hMc : ContinuousOn (fun s => ∫ v in Iio θ, p v s) (Icc 0 T) := fun s hs =>
        ((hmassDiff s hs.1).continuousWithinAt).mono (fun x hx => hx.1)
      have hTr : -tref ≤ T := by linarith
      have hPc : ContinuousOn P (Icc (-tref) T) := by
        rw [hP]
        have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := Q)
          (a := -tref) (b := T) (by
            rw [uIcc_of_le hTr]
            exact (hQc.mono (fun x (hx : x ∈ Icc (-tref) T) =>
              (hx.1 : -tref ≤ x))).integrableOn_Icc)
        rwa [uIcc_of_le hTr] at h
      have hNc : ContinuousOn (fun s => P s - P (s - tref)) (Icc 0 T) := by
        refine (hPc.mono ?_).sub (hPc.comp (continuousOn_id.sub continuousOn_const) ?_)
        · exact fun x hx => ⟨by linarith [hx.1], hx.2⟩
        · intro x hx; exact ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩
      rw [hF]
      exact hMc.add (hNc.congr (fun x hx => hsplit x hx.1))
    have hconst := constant_of_has_deriv_right_zero hFc (fun x hx => hFd x hx.1) T ⟨hT, le_rfl⟩
    simp only [hF] at hconst
    rw [hconst, zero_sub]
    exact hnorm
  · -- the stationary profile
    intro μ₀ σ₀ q hσ₀ hconst hstat v hv
    obtain ⟨hμ, hσe, hQe⟩ := hconst tref href
    obtain ⟨-, -, hQ0⟩ := hconst 0 le_rfl
    obtain ⟨hfc, hf2, -, hgc, -⟩ := hp tref href
    obtain ⟨-, -, hgi⟩ := hint tref href
    have hg0 : ∀ w, w < θ → pt w tref = 0 := fun w hw => by
      have h1 := htime w tref hw href
      have h2 : HasDerivWithinAt (fun s => p w s) 0 (Ici 0) tref :=
        (hasDerivWithinAt_const (x := tref) (s := Ici 0) (p w 0)).congr
          (fun s hs => hstat w s hw.le hs) (hstat w tref hw.le href)
      exact (uniqueDiffOn_Ici 0 tref href).eq_deriv _ h1 h2
    have hb := hbal tref href
    rw [hμ, hσe, sub_self, hQ0, hQe] at hb
    have hsol := stationary_solution hτ hσ₀ hreset hfc hf2 hgc hgi hb hg0 v hv
    rw [← hstat v tref hv.le href, hsol, stationaryProfile]
    simp only [sub_sub]



/-- **Population Fokker–Planck equation for leaky integrate-and-fire neurons.**
In the mean-field and diffusion approximations, the interspike dynamics are
`dV = (VL + μ(t) - V) / τ dt + σ(t) / sqrt(τ) dW`.
The first two kick moments give `μ ∝ meanKick * N * Q` and
`σ² ∝ meanSqKick * N * Q`; `hstats` records the proportionality constants.
The small-kick limit with `N J²` fixed is the modeling approximation underlying
`hbalance`, not a convergence assertion about finite spiking networks.

`hbalance` is the weak forward balance for the Ornstein–Uhlenbeck generator:
threshold crossings remove mass at rate `Q(t)` and insert it at `Vr` at rate
`Q(t - tref)`. Its point evaluations represent Dirac masses, not indicator densities.
From this balance the active density satisfies the Fokker–Planck operator away
from reset, and the flux equation distributionally on `V < θ`, with absorbing
threshold, threshold firing flux, and active-plus-refractory mass one.
For constant input statistics and a stationary density, the profile is
`stationaryProfile`, the displayed Heaviside-integral formula.

The nondegenerate diffusion hypothesis is `σ(t) > 0`. Classical interpretation
uses continuity, spatial `C²` regularity away from reset, a left threshold derivative,
and differentiation under the voltage integrals. Spatial `C²` regularity across
reset is not required. Integrability and the two lower-tail limits make the
boundary at minus infinity harmless. The rate has history on `[-tref, 0]`, and
`hnorm` normalizes the initial active and refractory populations together.

The hypotheses `_hN`, `_hmoment`, `_hscale`, `_hstats`, `_htail` and `_htestDiff` restate the
source's setting; the proof, through `lif_fokkerPlanck_of_balance`, does not use them.

Sources: G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston,
"The dynamic brain: from spiking neurons to neural masses and cortical fields",
PLoS Computational Biology 4(8) (2008), e1000092, "Mean-Field Models",
https://doi.org/10.1371/journal.pcbi.1000092;
N. Brunel and V. Hakim, "Fast global oscillations in networks of integrate-and-fire
neurons with low firing rates", Neural Computation 11 (1999), 1621–1671,
https://doi.org/10.1162/089976699300016179. -/
public theorem lif_fokkerPlanck
    (N : ℕ) (_hN : 0 < N) (τ VL θ Vr tref : ℝ)
    (hτ : 0 < τ) (hreset : Vr < θ) (href : 0 ≤ tref)
    (meanKick meanSqKick driftScale noiseScale : ℝ)
    (_hmoment : 0 ≤ meanSqKick) (_hscale : 0 < driftScale ∧ 0 < noiseScale)
    (μ σ Q : ℝ → ℝ) (p pt : ℝ → ℝ → ℝ)
    (_hstats : ∀ t : ℝ, 0 ≤ t →
      μ t = driftScale * meanKick * (N : ℝ) * Q t ∧
      σ t ^ 2 = noiseScale * meanSqKick * (N : ℝ) * Q t)
    (hσ : ∀ t : ℝ, 0 ≤ t → 0 < σ t)
    (hQ : ContinuousOn Q (Ici (-tref)) ∧ ∀ t ∈ Ici (-tref), 0 ≤ Q t)
    (hp : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun v => p v t) (Iic θ) ∧
      ContDiffOn ℝ 2 (fun v => p v t) (Iio θ \ {Vr}) ∧
      DifferentiableWithinAt ℝ (fun v => p v t) (Iic θ) θ ∧
      ContinuousOn (fun v => pt v t) (Iio θ) ∧
      ∀ v ∈ Iio θ, 0 ≤ p v t)
    (htime : ∀ (v t : ℝ), v < θ → 0 ≤ t →
      HasDerivWithinAt (fun s => p v s) (pt v t) (Ici 0) t)
    (hint : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun v => p v t) (Iio θ) ∧
      IntegrableOn (fun v => v * p v t) (Iio θ) ∧
      IntegrableOn (fun v => pt v t) (Iio θ))
    (_htail : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun v => p v t) atBot (𝓝 0) ∧
      Tendsto (fun v => v * p v t) atBot (𝓝 0))
    (hmassDiff : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s)
        (∫ v in Iio θ, pt v t) (Ici 0) t)
    (_htestDiff : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      HasDerivWithinAt (fun s => ∫ v in Iio θ, p v s * φ v)
        (∫ v in Iio θ, pt v t * φ v) (Ici 0) t)
    (hbalance : ∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ, p v t *
          ((VL + μ t - v) / τ * deriv φ v +
            (σ t ^ 2 / (2 * τ)) * deriv (deriv φ) v)) +
          Q (t - tref) * φ Vr - Q t * φ θ)
    (hnorm : (∫ v in Iio θ, p v 0) + (∫ u in (-tref)..0, Q u) = 1) :
    (∀ (t v : ℝ), 0 ≤ t → v < θ → v ≠ Vr →
      pt v t = MathlibExt.Probability.FokkerPlanck.fokkerPlanckOp
        (σ t ^ 2 / (2 * τ)) (ouDrift τ VL (μ t))
        (fun x => extendDensity θ (fun w => p w t) (x 0)) (fun _ => v) ∧
      pt v t = (σ t ^ 2 / (2 * τ)) * deriv (deriv (fun w => p w t)) v +
        deriv (fun w => ((w - VL - μ t) / τ) * p w t) v) ∧
    (∀ (t v : ℝ), 0 ≤ t → v < θ → v ≠ Vr →
      populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v =
        -((v - VL - μ t) / τ) * p v t -
          (σ t ^ 2 / (2 * τ)) * deriv (fun w => p w t) v) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Iio θ →
      IntegrableOn (fun v =>
        populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v * deriv φ v) (Iio θ) ∧
      (∫ v in Iio θ, pt v t * φ v) =
        (∫ v in Iio θ,
          populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) v * deriv φ v) +
            Q (t - tref) * φ Vr) ∧
    (∀ (t : ℝ), 0 ≤ t →
      p θ t = 0 ∧
      Q t = populationFlux τ VL θ (μ t) (σ t) (fun w => p w t) θ ∧
      Q t = -(σ t ^ 2 / (2 * τ)) * derivWithin (fun v => p v t) (Iic θ) θ) ∧
    (∀ (t : ℝ), 0 ≤ t →
      (∫ v in Iio θ, p v t) + (∫ u in (t - tref)..t, Q u) = 1) ∧
    (∀ (μ₀ σ₀ q : ℝ), 0 < σ₀ →
      (∀ t : ℝ, 0 ≤ t → μ t = μ₀ ∧ σ t = σ₀ ∧ Q t = q) →
      (∀ (v t : ℝ), v ≤ θ → 0 ≤ t → p v t = p v 0) →
      ∀ v : ℝ, v < θ → p v 0 = stationaryProfile τ VL θ Vr μ₀ σ₀ q v) :=
  lif_fokkerPlanck_of_balance τ VL θ Vr tref hτ hreset href μ σ Q p pt hσ hQ hp htime hint
    hmassDiff hbalance hnorm

end WantedExt.Biology.PopulationFokkerPlanckWanted
