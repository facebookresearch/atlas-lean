/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.EquilibriumResidualMeasure
public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.Queueing.TransformMoments
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Layercake

/-! # The stationary waiting-time variance in a first-come, first-served M/G/1 queue -/

public section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory.Queueing

private noncomputable abbrev L (μ : Measure ℝ) (s : ℝ) := mgf id μ (-s)

private lemma int_exp_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hn : 0 ≤ᵐ[μ] X) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x ↦ exp (-s * X x)) μ := by
  simpa only [mul_neg, neg_mul] using integrable_exp_mul_of_le (X := fun x ↦ -X x) s 0 hs
    hX.neg (hn.mono fun x hx ↦ neg_nonpos.mpr hx)

private lemma int_exp_interval (c z : ℝ) (hc : c ≠ 0) :
    ∫ a in (0 : ℝ)..z, exp (c * a) = (exp (c * z) - 1) / c := by
  rw [intervalIntegral.integral_comp_mul_left exp hc, integral_exp]
  simp [div_eq_inv_mul]

-- Conditional transform of the next wait, with the current workload plus service fixed at z.
private lemma gap_step {r s z : ℝ} (hr : 0 < r) (hs : s < r) (hz : 0 ≤ z) :
    ∫ a, exp (-s * max 0 (z - a)) ∂expMeasure r =
      (r * exp (-s * z) - s * exp (-r * z)) / (r - s) := by
  let g := fun a ↦ r * exp (-(r * a)) * exp (-s * max 0 (z - a))
  have hleft : EqOn g (fun a ↦ (r * exp (-s * z)) * exp ((s - r) * a)) (Ioc 0 z) := by
    intro a ha; dsimp [g]; rw [max_eq_right (sub_nonneg.mpr ha.2)]
    rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]; congr 2; ring
  have hright : EqOn g (fun a ↦ r * exp (-r * a)) (Ioi z) := by
    intro a ha; dsimp [g]; rw [max_eq_left (sub_nonpos.mpr ha.le)]; simp [neg_mul]
  rw [integral_expMeasure_eq_setIntegral hr]; change (∫ a in Ioi 0, g a) = _
  rw [← Ioc_union_Ioi_eq_Ioi hz, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (Continuous.integrableOn_Ioc (by dsimp [g]; fun_prop))
    (IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) z).const_mul r)
      hright.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc hleft, setIntegral_congr_fun measurableSet_Ioi hright,
    integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hz,
    int_exp_interval _ _ (sub_ne_zero.mpr hs.ne), integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  have he : exp (-s * z) * exp ((s - r) * z) = exp (-r * z) := by rw [← exp_add]; congr 1; ring
  generalize exp (-s * z) = X, exp ((s - r) * z) = Y, exp (-r * z) = Z at he ⊢
  rw [← he]; field_simp [sub_ne_zero.mpr hs.ne, sub_ne_zero.mpr hs.ne']; ring

private lemma embedded_transform {r s : ℝ} {W B : Measure ℝ} [IsProbabilityMeasure W]
    [IsProbabilityMeasure B] (hr : 0 < r) (hs : 0 < s) (hsr : s < r)
    (hw : 0 ≤ᵐ[W] id) (hb : 0 ≤ᵐ[B] id)
    (hstat : (((W.prod B).prod (expMeasure r)).map
      (fun p : (ℝ × ℝ) × ℝ ↦ max 0 (p.1.1 + p.1.2 - p.2))) = W) :
    L W s * (r * L B s + s - r) = s * (L W r * L B r) := by
  let ν := W.prod B
  let T := fun p : ℝ × ℝ ↦ p.1 + p.2
  have hT : 0 ≤ᵐ[ν] T := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw,
      Measure.quasiMeasurePreserving_snd.ae hb]
      with p hx hy; exact add_nonneg hx hy
  let F := fun p : (ℝ × ℝ) × ℝ ↦ exp (-s * max 0 (T p.1 - p.2))
  let _ := isProbabilityMeasure_expMeasure hr
  have hi : Integrable F (ν.prod (expMeasure r)) :=
    int_exp_neg (μ := ν.prod (expMeasure r)) (X := fun p : (ℝ × ℝ) × ℝ ↦ max 0 (T p.1 - p.2))
      (by dsimp [T]; fun_prop)
      (ae_of_all _ fun _ ↦ le_max_left ..) hs.le
  have hiT (v : ℝ) (hv : 0 ≤ v) : Integrable (fun p ↦ exp (-v * T p)) ν :=
    int_exp_neg (by dsimp [T]; fun_prop) hT hv
  have hLT (v : ℝ) : ∫ p, exp (-v * T p) ∂ν = L W v * L B v := by
    simp only [T, mul_add, Real.exp_add, ν]
    exact integral_prod_mul (fun x : ℝ ↦ exp (-v * x)) (fun x : ℝ ↦ exp (-v * x))
  have hI : L W s = (r * (L W s * L B s) - s * (L W r * L B r)) / (r - s) := by
    calc L W s = ∫ p, F p ∂ν.prod (expMeasure r) := by
          change (∫ x, exp (-s * x) ∂W) = _
          conv_lhs => rw [← hstat, integral_map (by fun_prop) (by fun_prop)]
         _ = ∫ p, (r * exp (-s * T p) - s * exp (-r * T p)) / (r - s) ∂ν := by
          rw [integral_prod _ hi]; exact integral_congr_ae (hT.mono fun p hp ↦ gap_step hr hsr hp)
         _ = _ := by
           rw [integral_div, integral_sub ((hiT s hs.le).const_mul r) ((hiT r hr.le).const_mul s),
             integral_const_mul, integral_const_mul, hLT, hLT]
  have := (eq_div_iff (sub_ne_zero.mpr hsr.ne')).mp hI; linarith

private lemma residual_transform {B : Measure ℝ} [IsProbabilityMeasure B] (hB : 0 ≤ᵐ[B] id)
    (h₁ : Integrable id B) (hm : 0 < ∫ x, x ∂B) {s : ℝ} (hs : 0 < s) :
    L (equilibriumResidualMeasure B) s * (∫ x, x ∂B) = (1 - L B s) / s := by
  let m := ∫⁻ x, ENNReal.ofReal x ∂B
  have hmn : ENNReal.ofReal (∫ x, x ∂B) = m := ofReal_integral_eq_lintegral_ofReal h₁ hB
  have hpos : 0 ≤ ∫ x, x ∂B := integral_nonneg_of_ae hB
  have htail : Measurable (fun t : ℝ ↦ B (Ioi t)) :=
    Antitone.measurable fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)
  have hI := lintegral_comp_eq_lintegral_meas_lt_mul B hB measurable_id.aemeasurable
    (g := fun t ↦ exp (-s * t)) (fun t _ ↦
      (by fun_prop : Continuous (fun t : ℝ ↦ exp (-s * t))).intervalIntegrable 0 t)
    (ae_of_all _ fun t ↦ (exp_pos _).le)
  have hpt (t : ℝ) : ∫ a in (0 : ℝ)..t, exp (-s * a) = (1 - exp (-s * t)) / s := by
    rw [int_exp_interval _ _ (neg_ne_zero.mpr hs.ne')]; ring
  simp only [id_eq, hpt] at hI
  have hLap : Integrable (fun x : ℝ ↦ exp (-s * x)) B := int_exp_neg aemeasurable_id hB hs.le
  have hint : Integrable (fun x ↦ (1 - exp (-s * x)) / s) B :=
    ((integrable_const (1 : ℝ)).sub hLap).div_const s
  have hn : 0 ≤ᵐ[B] fun x ↦ (1 - exp (-s * x)) / s := by
    filter_upwards [hB] with x hx
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs.le) hx))) hs.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn, integral_div,
    integral_sub (integrable_const _) hLap, integral_const, probReal_univ,
    one_smul] at hI
  change (∫ x, exp (-s * x) ∂equilibriumResidualMeasure B) * _ = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (exp_pos _).le) (by fun_prop),
    equilibriumResidualMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _
      (htail.div_const _) (by fun_prop), ← restrict_Ioi_eq_restrict_Ici]
  simp only [Pi.mul_apply, div_eq_mul_inv]
  change (∫⁻ t in Ioi 0, B (Ioi t) * m⁻¹ * ENNReal.ofReal (exp (-s * t))).toReal * _ = _
  change ENNReal.ofReal ((1 - L B s) / s) =
    ∫⁻ t in Ioi 0, B (Ioi t) * ENNReal.ofReal (exp (-s * t)) at hI
  simp_rw [mul_right_comm (B (Ioi _)) m⁻¹]
  rw [lintegral_mul_const m⁻¹ (f := fun t ↦ B (Ioi t) * ENNReal.ofReal (exp (-s * t)))
      (htail.fun_mul (by fun_prop)), ← hI, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← hmn, ENNReal.toReal_ofReal hpos, ENNReal.toReal_ofReal]
  · field_simp [hm.ne']
  · change 0 ≤ (1 - ∫ x, exp (-s * x) ∂B) / s
    simpa only [integral_div, integral_sub (integrable_const _) hLap,
      integral_const, probReal_univ, one_smul] using integral_nonneg_of_ae hn

-- The endpoint theorem is in extended reals: converting the waiting-time limits back to
-- ordinary integrals proves finiteness, rather than silently using a totalized integral.
private noncomputable abbrev moment (μ : Measure ℝ) (k : ℕ) := ∫⁻ x, ENNReal.ofReal x ^ k ∂μ
private noncomputable abbrev signedD (μ : Measure ℝ) (k : ℕ) (s : ℝ) :=
  (-1 : ℝ) ^ k * iteratedDeriv k (L μ) s

private lemma endpoint {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : 0 ≤ᵐ[μ] id) (k : ℕ) :
    (∀ s > 0, DifferentiableAt ℝ (iteratedDeriv k (L μ)) s) ∧
    Tendsto (fun s ↦ (signedD μ k s : EReal)) (𝓝[>] 0) (𝓝 (moment μ k : EReal)) :=
  WantedExt.Probability.QueueingTransformMomentsWanted.queueing_transform_moment_limits.2.1
    μ id measurable_id hn k

private lemma moment_real {μ : Measure ℝ} (hn : 0 ≤ᵐ[μ] id) (k : ℕ) :
    (∫ x, x ^ k ∂μ) = (moment μ k).toReal := by
  have hp : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ k := hn.mono fun x hx ↦ pow_nonneg hx k
  rw [integral_eq_lintegral_of_nonneg_ae hp (by fun_prop)]
  exact congrArg ENNReal.toReal (lintegral_congr_ae (hn.mono fun x hx ↦ ENNReal.ofReal_pow hx k))

private lemma moment_finite_iff {μ : Measure ℝ} (hn : 0 ≤ᵐ[μ] id) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ ↔ moment μ k < ∞ := by
  have h := lintegral_ofReal_ne_top_iff_integrable (μ := μ) (by fun_prop)
    (hn.mono fun x hx ↦ pow_nonneg hx k)
  rw [lintegral_congr_ae (hn.mono fun x hx ↦ ENNReal.ofReal_pow hx k)] at h
  exact h.symm.trans lt_top_iff_ne_top.symm

private lemma boundary {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : 0 ≤ᵐ[μ] id)
    (k : ℕ) (hi : Integrable (fun x : ℝ ↦ x ^ k) μ) :
    Tendsto (signedD μ k) (𝓝[>] 0) (𝓝 (∫ x, x ^ k ∂μ)) := by
  have hfin := ((moment_finite_iff hn k).mp hi).ne
  apply EReal.tendsto_coe.mp; rw [moment_real hn k]
  rw [EReal.coe_ennreal_toReal hfin]; exact (endpoint hn k).2

private lemma finite_from_boundary {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : 0 ≤ᵐ[μ] id)
    (k : ℕ) {v : ℝ} (hv : Tendsto (signedD μ k) (𝓝[>] 0) (𝓝 v)) :
    Integrable (fun x : ℝ ↦ x ^ k) μ ∧ ∫ x, x ^ k ∂μ = v := by
  have he := tendsto_nhds_unique (endpoint hn k).2 (EReal.tendsto_coe.mpr hv)
  have hfin : moment μ k ≠ ∞ := by
    intro h; rw [h, EReal.coe_ennreal_top] at he; exact EReal.coe_ne_top _ he.symm
  refine ⟨(moment_finite_iff hn k).mpr (lt_top_iff_ne_top.mpr hfin), ?_⟩
  rw [moment_real hn k]; simpa only [EReal.toReal_coe, EReal.toReal_coe_ennreal] using
    congrArg EReal.toReal he

private lemma laplace_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (hn : 0 ≤ᵐ[μ] id) :
    Tendsto (L μ) (𝓝[>] 0) (𝓝 1) := by
  have e : signedD μ 0 = L μ := by funext s; simp [signedD]
  simpa only [e, pow_zero, integral_const, probReal_univ, one_smul] using boundary hn 0 (by simp)

-- Differentiate the local identity F(1-ρH)=c twice, only inside the transform domain.
private lemma transfer {F H : ℝ → ℝ} {ρ r : ℝ} (hr : 0 < r) (hρ : ρ < 1)
    (hf : ∀ s > 0, DifferentiableAt ℝ F s ∧ DifferentiableAt ℝ (deriv F) s)
    (hh : ∀ s > 0, DifferentiableAt ℝ H s ∧ DifferentiableAt ℝ (deriv H) s)
    (hf0 : Tendsto F (𝓝[>] 0) (𝓝 1)) (hh0 : Tendsto H (𝓝[>] 0) (𝓝 1))
    {a b c : ℝ} (hh1 : Tendsto (deriv H) (𝓝[>] 0) (𝓝 (-a)))
    (hh2 : Tendsto (deriv (deriv H)) (𝓝[>] 0) (𝓝 b))
    (eqn : ∀ s ∈ Ioo 0 r, F s * (1 - ρ * H s) = c) :
    let m := ρ * a / (1 - ρ)
    Tendsto (deriv F) (𝓝[>] 0) (𝓝 (-m)) ∧
      Tendsto (deriv (deriv F)) (𝓝[>] 0) (𝓝 (2 * m ^ 2 + ρ * b / (1 - ρ))) := by
  intro m
  let D := fun s ↦ 1 - ρ * H s
  have hD {s} (hs : 0 < s) : HasDerivAt D (-(ρ * deriv H s)) s := by
    simpa only [D, Pi.sub_def, zero_sub] using
      (hasDerivAt_const s (1 : ℝ)).sub ((hh s hs).1.hasDerivAt.const_mul ρ)
  have one (s) (hs : s ∈ Ioo 0 r) : deriv F s * D s - F s * (ρ * deriv H s) = 0 := by
    have e : (fun t ↦ F t * D t) =ᶠ[𝓝 s] fun _ ↦ c := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using eqn t ht
    have h := ((hf s hs.1).1.hasDerivAt.mul (hD hs.1)).congr_of_eventuallyEq e.symm
    linarith [h.unique (hasDerivAt_const s c)]
  have two (s) (hs : s ∈ Ioo 0 r) : deriv (deriv F) s * D s =
      2 * ρ * deriv F s * deriv H s + ρ * F s * deriv (deriv H) s := by
    have e : (fun t ↦ deriv F t * D t - F t * (ρ * deriv H t)) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using one t ht
    have dh := ((hf s hs.1).2.hasDerivAt.mul (hD hs.1)).sub
      ((hf s hs.1).1.hasDerivAt.mul ((hh s hs.1).2.hasDerivAt.const_mul ρ))
    have h := dh.congr_of_eventuallyEq e.symm
    linarith [h.unique (hasDerivAt_const s (0 : ℝ))]
  have hD0 : Tendsto D (𝓝[>] 0) (𝓝 (1 - ρ)) := by simpa [D] using (hh0.const_mul ρ).const_sub 1
  have nz := (sub_pos.mpr hρ).ne'
  have near : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 r ∧ D s ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hr, hD0.eventually_ne nz] with s hs hn using ⟨hs, hn⟩
  have h1 : Tendsto (deriv F) (𝓝[>] 0) (𝓝 (-m)) := by
    have hl := ((hf0.mul (hh1.const_mul ρ)).div hD0 nz).congr' (near.mono fun s hs ↦
      (div_eq_iff hs.2).mpr (by linarith [one s hs.1] : F s * (ρ * deriv H s) = deriv F s * D s))
    convert hl using 2; dsimp [m]; ring
  refine ⟨h1, ?_⟩
  have hl := ((((h1.const_mul (2 * ρ)).mul hh1).add ((hf0.const_mul ρ).mul hh2)).div hD0 nz).congr'
    (near.mono fun s hs ↦ (div_eq_iff hs.2).mpr (two s hs.1).symm)
  convert hl using 2; dsimp [m]; field_simp

private lemma residual_nn (B : Measure ℝ) : 0 ≤ᵐ[equilibriumResidualMeasure B] id := by
  rw [equilibriumResidualMeasure_eq_withDensity]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)

private lemma nonneg_of_no_negative_mass {B : Measure ℝ} (hb : B (Iio 0) = 0) : 0 ≤ᵐ[B] id := by
  apply ae_iff.mpr; simp only [Pi.zero_apply, id_eq, not_le]; exact hb

private lemma residual_moment {B : Measure ℝ} (hb : B (Iio 0) = 0)
    (h₁ : Integrable id B) (hm : 0 < ∫ x, x ∂B) (n : ℕ)
    (hpow : Integrable (fun x : ℝ ↦ x ^ (n + 1)) B) :
    Integrable (fun x : ℝ ↦ x ^ n) (equilibriumResidualMeasure B) ∧
      ∫ x, x ^ n ∂equilibriumResidualMeasure B =
        (∫ x, x ^ (n + 1) ∂B) / ((n + 1 : ℕ) * (∫ x, x ∂B)) := by
  have hb₀ := nonneg_of_no_negative_mass hb
  let R := equilibriumResidualMeasure B
  have hR : 0 ≤ᵐ[R] id := residual_nn B
  have hmean := ofReal_integral_eq_lintegral_ofReal h₁ hb₀
  simp only [id_eq] at hmean
  have hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂B := by rw [← hmean]; exact ENNReal.ofReal_pos.mpr hm
  have hfin : (∫⁻ x, ENNReal.ofReal x ∂B) < ∞ := by rw [← hmean]; exact ENNReal.ofReal_lt_top
  have eqn := lintegral_pow_equilibriumResidualMeasure hb hpos hfin n
  have e := lintegral_congr_ae (hR.mono fun x hx ↦ ENNReal.ofReal_pow hx n)
  simp only [id_eq, R] at e
  rw [e,
    ← ofReal_integral_eq_lintegral_ofReal hpow (hb₀.mono fun x hx ↦ pow_nonneg hx _),
    ← hmean] at eqn
  have hden : 0 < ((n + 1 : ℕ) : ℝ) * (∫ x, x ∂B) := by positivity
  have he : moment R n = ENNReal.ofReal ((∫ x, x ^ (n + 1) ∂B) / ((n + 1 : ℕ) * (∫ x, x ∂B))) := by
    rw [ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact eqn
  refine ⟨(moment_finite_iff hR n).mpr (he ▸ ENNReal.ofReal_lt_top), ?_⟩
  rw [moment_real hR n, he]; apply ENNReal.toReal_ofReal
  exact div_nonneg (integral_nonneg_of_ae
    (hb₀.mono fun x hx ↦ pow_nonneg (show 0 ≤ x from hx) _)) hden.le

/-- **Variance of the waiting time in the M/G/1 queue.** Consider a single FCFS server with
Poisson arrivals of rate $\lambda>0$ and independent identically distributed nonnegative
service times $B$ of positive mean and finite third moment. Write $\rho=\lambda E[B]<1$.
Let $W$ have a stationary arrival-epoch waiting law, excluding the customer’s own service:
for independent $W,B,A$ with $A$ exponential of rate $\lambda$, the law of $\max(0,W+B-A)$
is again the law of $W$.
Let $R$ have the residual service law at a busy arrival, with density $P(B>t)/E[B]$ on
$t\ge0$. The unconditional wait $W$ and the residual service time $R$ have finite second moments.
The residual moments are $E[R]=E[B^2]/(2E[B])$ and $E[R^2]=E[B^3]/(3E[B])$. The wait satisfies
$E[W]=\rho E[R]/(1-\rho)$ and $E[W^2]=2E[W]^2+\rho E[R^2]/(1-\rho)$.
Its variance is $\rho(\rho E[R]^2+(1-\rho)E[R^2])/(1-\rho)^2$.

Source: I. Adan and J. Resing, *Queueing Systems* (26 March 2015),
[§7.5, (7.10)–(7.13), pp. 68–69](https://www.win.tue.nl/~iadan/queueing.pdf#page=68),
for the recursion, and [§§7.7–7.8, pp. 71–72](https://www.win.tue.nl/~iadan/queueing.pdf#page=71),
for the residual moments and the variance following (7.17). The notes calculate using densities;
here the service law may have atoms and the wait’s second moment is proved finite. -/
theorem mg1_waiting_time_variance (B W : Measure ℝ) [IsProbabilityMeasure B]
    [IsProbabilityMeasure W]
    (rate : ℝ) (hrate : 0 < rate) (hb : B (Iio 0) = 0) (hb₃ : MemLp id 3 B)
    (hm : 0 < ∫ x, x ∂B) (hload : rate * (∫ x, x ∂B) < 1)
    (hstat : (((W.prod B).prod (expMeasure rate)).map
      (fun p : (ℝ × ℝ) × ℝ ↦ max 0 (p.1.1 + p.1.2 - p.2))) = W) :
    let R := equilibriumResidualMeasure B
    let ρ := rate * (∫ x, x ∂B)
    MemLp id 2 W ∧ MemLp id 2 R ∧
    (∫ t, t ∂R) = (∫ x, x ^ 2 ∂B) / (2 * ∫ x, x ∂B) ∧
    (∫ t, t ^ 2 ∂R) = (∫ x, x ^ 3 ∂B) / (3 * ∫ x, x ∂B) ∧
    (∫ x, x ∂W) = ρ * (∫ t, t ∂R) / (1 - ρ) ∧
    (∫ x, x ^ 2 ∂W) = 2 * (∫ x, x ∂W) ^ 2 + ρ * (∫ t, t ^ 2 ∂R) / (1 - ρ) ∧
    Var[id; W] = ρ / (1 - ρ) ^ 2 * (ρ * (∫ t, t ∂R) ^ 2 + (1 - ρ) * (∫ t, t ^ 2 ∂R)) := by
  intro R ρ
  let upd := fun p : (ℝ × ℝ) × ℝ ↦ max 0 (p.1.1 + p.1.2 - p.2)
  have hw : 0 ≤ᵐ[W] id := by
    change ∀ᵐ x ∂W, 0 ≤ x; rw [← hstat]
    exact (ae_map_iff (by fun_prop : AEMeasurable upd _) measurableSet_Ici).mpr
      (ae_of_all _ fun p ↦ le_max_left ..)
  have hb₀ := nonneg_of_no_negative_mass hb
  have h₁ : Integrable id B := hb₃.integrable (by norm_num)
  have mb (k : ℕ) (hk : k ≤ 3) : Integrable (fun x : ℝ ↦ x ^ k) B := by
    have h : MemLp id (k : ℝ≥0∞) B := hb₃.mono_exponent (by exact_mod_cast hk)
    exact h.integrable_norm_pow'.congr (hb₀.mono fun x hx ↦ by
      change ‖x‖ ^ k = x ^ k; rw [Real.norm_of_nonneg (show 0 ≤ x from hx)])
  obtain ⟨hiR, eR⟩ := residual_moment hb h₁ hm 1 (mb 2 (by decide))
  obtain ⟨hiR₂, eR₂⟩ := residual_moment hb h₁ hm 2 (mb 3 (by decide))
  have hR : 0 ≤ᵐ[R] id := residual_nn B
  have hmean := ofReal_integral_eq_lintegral_ofReal h₁ hb₀
  simp only [id_eq] at hmean
  let _ : IsProbabilityMeasure R := ⟨equilibriumResidualMeasure_univ hb
    (by rw [← hmean]; exact ENNReal.ofReal_pos.mpr hm)
    (by rw [← hmean]; exact ENNReal.ofReal_lt_top)⟩
  have eqn (s : ℝ) (hs : s ∈ Ioo 0 rate) : L W s * (1 - ρ * L R s) = L W rate * L B rate := by
    have e := embedded_transform hrate hs.1 hs.2 hw hb₀ hstat
    have hr := (eq_div_iff hs.1.ne').mp (residual_transform hb₀ h₁ hm hs.1)
    dsimp only [ρ, R] at *
    apply (mul_left_cancel₀ hs.1.ne'); linear_combination e - rate * L W s * hr
  have diff {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : 0 ≤ᵐ[μ] id) (s : ℝ) (hs : 0 < s) :
      DifferentiableAt ℝ (L μ) s ∧ DifferentiableAt ℝ (deriv (L μ)) s :=
    ⟨by simpa using (endpoint h 0).1 s hs, by simpa using (endpoint h 1).1 s hs⟩
  have d₁ (μ : Measure ℝ) : signedD μ 1 = fun s ↦ -deriv (L μ) s := by funext s; simp [signedD]
  have d₂ (μ : Measure ℝ) : signedD μ 2 = deriv (deriv (L μ)) := by
    funext s; simp [signedD, iteratedDeriv_succ, iteratedDeriv_zero]
  have hr1 := (boundary hR 1 hiR).neg
  rw [d₁] at hr1
  have hr2 := boundary hR 2 hiR₂
  rw [d₂] at hr2
  have limits := transfer hrate hload (diff hw) (diff hR) (laplace_zero hw) (laplace_zero hR)
    (by simpa using hr1) hr2 eqn
  obtain ⟨_, em⟩ := finite_from_boundary hw 1 (by simpa [d₁] using limits.1.neg)
  obtain ⟨iw2, es⟩ := finite_from_boundary hw 2 (by simpa [d₂] using limits.2)
  simp only [pow_one] at em eR
  have mw := (memLp_two_iff_integrable_sq (f := id) (by fun_prop)).mpr iw2
  refine ⟨mw, (memLp_two_iff_integrable_sq (f := id) (by fun_prop)).mpr hiR₂,
    by simpa using eR, by simpa using eR₂, em, by rwa [em], ?_⟩
  rw [variance_eq_sub mw]; change (∫ x, x ^ 2 ∂W) - (∫ x, x ∂W) ^ 2 = _
  rw [es, em]; dsimp only [ρ]; field_simp [(sub_pos.mpr hload).ne']; ring

end ProbabilityTheory.Queueing
