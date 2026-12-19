/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.DiscountedMass
public import MathlibExt.Analysis.LaplaceTransform.SpeedConcavity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Distributions.Uniform
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Variation in aging speed and the Euler–Lotka equation

A division at physiological age `a` takes time `a / v` at speed `v`. The normalized transform
has target `1 / 2`, since division produces two daughters. All conclusions concern the scalar
renewal equations. No claim is made about regularity of eigenvectors of the transport equation.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology EulerLotka

namespace CellAging

/-- With age weight `ψ` against measure `μ` and independent speed law `ρ`, this is the integral
of `ψ(a) exp(-ra/v)` against `μ × ρ`. With probability normalization the Euler–Lotka equation
for binary division is `renewal μ ψ ρ r = 1/2`. A point mass gives the fixed-speed response.

Sources: A. Olivier, arXiv:1602.06970v2, equations (10)–(11), p. 8. -/
noncomputable def renewal (μ : Measure ℝ) (ψ : ℝ → ℝ) (ρ : Measure ℝ) (r : ℝ) : ℝ :=
  discountedMass (μ.prod ρ) (fun p => ψ p.1) (fun p => p.1 / p.2) r

private theorem positiveTime {μ ρ : Measure ℝ}
    (ha : ∀ᵐ a ∂μ, 0 < a) (hv : ∀ᵐ v ∂ρ, 0 < v) :
    ∀ᵐ p ∂μ.prod ρ, 0 < p.1 / p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hv] with p hp hq using div_pos hp hq

/-- The binary renewal transform is strictly decreasing on nonnegative rates, and the
Euler–Lotka equation has exactly one positive solution.

* The age measure is s-finite.
* The age weight is integrable, almost everywhere nonnegative, and has integral one.
* Age is strictly positive almost everywhere for the age measure.
* The independent speed law is a probability measure and speeds are almost surely positive.

Sources: A. Olivier, arXiv:1602.06970v2, equations (10)–(11) and proof of Theorem 4, pp. 8–9. -/
theorem renewal_roots {μ ρ : Measure ℝ} [SFinite μ] [IsProbabilityMeasure ρ] {ψ : ℝ → ℝ}
    (hi : Integrable ψ μ) (hn : 0 ≤ᵐ[μ] ψ) (hm : (∫ a, ψ a ∂μ) = 1)
    (ha : ∀ᵐ a ∂μ, 0 < a) (hv : ∀ᵐ v ∂ρ, 0 < v) :
    StrictAntiOn (renewal μ ψ ρ) (Ici 0) ∧ ∃! r, 0 < r ∧ renewal μ ψ ρ r = 1 / 2 := by
  have hw := hi.comp_fst ρ
  have mass : (∫ p : ℝ × ℝ, ψ p.1 ∂μ.prod ρ) = 1 := by
    rw [integral_prod _ hw]
    simpa using hm
  have H := discountedMass_roots hw (Measure.quasiMeasurePreserving_fst.ae hn)
    (show 0 < ∫ p : ℝ × ℝ, ψ p.1 ∂μ.prod ρ by rw [mass]; norm_num)
    (show AEMeasurable (fun p : ℝ × ℝ => p.1 / p.2) (μ.prod ρ) by fun_prop)
    (positiveTime ha hv)
  exact ⟨H.1, H.2 (1 / 2) (by rw [mass]; constructor <;> norm_num)⟩

private theorem kernelInt {μ ρ : Measure ℝ} [IsProbabilityMeasure ρ] {ψ : ℝ → ℝ}
    (hi : Integrable ψ μ) (hn : 0 ≤ᵐ[μ] ψ) (ha : ∀ᵐ a ∂μ, 0 < a) (hv : ∀ᵐ v ∂ρ, 0 < v)
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun p : ℝ × ℝ => ψ p.1 * exp (-(r * p.1) / p.2)) (μ.prod ρ) := by
  apply (hi.comp_fst ρ).mono'
    ((hi.aestronglyMeasurable.comp_fst).mul
      (Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_fst).neg.div
        measurable_snd)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae hv]
    with p hp h1 h2
  change ‖ψ p.1 * exp (-(r * p.1) / p.2)‖ ≤ ψ p.1
  rw [Real.norm_of_nonneg (mul_nonneg hp (exp_pos _).le)]
  exact mul_le_of_le_one_right hp (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hr h1.le)) h2.le))

private theorem asProduct (μ ρ : Measure ℝ) (ψ : ℝ → ℝ) (r : ℝ) : renewal μ ψ ρ r =
    ∫ p : ℝ × ℝ, ψ p.1 * exp (-(r * p.1) / p.2) ∂μ.prod ρ := by
  simp only [renewal, discountedMass, mul_div_assoc, neg_div]

private theorem fixed_eq {μ : Measure ℝ} [SFinite μ] {ψ : ℝ → ℝ} (hi : Integrable ψ μ)
    (hn : 0 ≤ᵐ[μ] ψ) (ha : ∀ᵐ a ∂μ, 0 < a) {v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) :
    renewal μ ψ (Measure.dirac v) r = ∫ a, ψ a * exp (-(r * a) / v) ∂μ := by
  rw [asProduct, integral_prod _ (kernelInt hi hn ha (by simpa using hv) hr)]
  simp

/-- Variability in the aging speed strictly lowers the positive Euler–Lotka root.
A finite-age density may be extended by zero past its last age.

* The division-age density is measurable on `ℝ` and integrable on `(0,∞)` with integral one.
* It is nonnegative and nonincreasing on `(0,∞)`.
* The independent speed law is a probability measure supported almost surely in `[l,u]`, `l > 0`.
* Speed is integrable and is not almost surely equal to its mean.
* The positive rates `r` and `q` solve the fixed-mean and mixed equations, respectively.

Sources: A. Olivier, arXiv:1602.06970v2, Theorem 4(i), pp. 8–9; density formulation here. -/
theorem malthus_lt_of_antitone_density {ψ : ℝ → ℝ} (hs : Measurable ψ)
    (hi : IntegrableOn ψ (Ioi 0)) (hn : ∀ a > 0, 0 ≤ ψ a) (hm : (∫ a in Ioi 0, ψ a) = 1)
    (hd : AntitoneOn ψ (Ioi 0)) {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {l u : ℝ}
    (hl : 0 < l) (hv : ∀ᵐ v ∂ρ, v ∈ Icc l u) (hvi : Integrable id ρ)
    (hne : ¬id =ᵐ[ρ] fun _ => ∫ v, v ∂ρ) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hfixed : renewal (volume.restrict (Ioi 0)) ψ (Measure.dirac (∫ v, v ∂ρ)) r = 1 / 2)
    (hmixed : renewal (volume.restrict (Ioi 0)) ψ ρ q = 1 / 2) : q < r := by
  have ha : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), 0 < a := ae_restrict_mem measurableSet_Ioi
  have hψ : 0 ≤ᵐ[volume.restrict (Ioi 0)] ψ := ha.mono fun a h => hn a h
  have hp := hv.mono fun v h => hl.trans_le h.1
  have hbar : 0 < ∫ v, v ∂ρ := by
    have h := integral_mono_ae (integrable_const l) hvi (hv.mono fun v h => h.1)
    exact hl.trans_le (by simpa using h)
  have sub : Icc l u ⊆ Ioi 0 := fun _ h => hl.trans_le h.1
  have conc := strictConcaveOn_speedLaplace hs hi hn (by rw [hm]; norm_num) hd hr
  have hK := kernelInt hi hψ ha hp hr.le
  apply root_lt_of_strictConcaveOn (v := id) hvi isClosed_Icc hv hne
    (conc.subset sub (convex_Icc _ _)) ((conc.concaveOn.continuousOn isOpen_Ioi).mono sub)
    hK.integral_prod_right (renewal_roots hi hψ hm ha hp).1.antitoneOn hr.le hq.le
  · exact (asProduct _ _ _ _).trans (integral_prod_symm _ hK)
  · rw [hmixed]
    rw [fixed_eq hi hψ ha hbar hr.le] at hfixed
    exact hfixed.symm

/-- The hazard `B(a) = 2a/(1-a²)` on `0 ≤ a < 1`. Its values outside that interval are not
used as hazards; division at zero denominator is totalized in Lean.

Sources: Constructed here for the finite-age specifications in Olivier, arXiv:1602.06970v2, §2.2. -/
noncomputable def finiteAgeHazard (a : ℝ) : ℝ := 2 * a / (1 - a ^ 2)

private theorem den_pos {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) : 0 < 1 - a ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1 + a by linarith [ha.1])]

private theorem cumulative {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    (∫ x in 0..a, finiteAgeHazard x) = -log (1 - a ^ 2) := by
  have sub : uIcc 0 a ⊆ Ico 0 1 := by
    rw [uIcc_of_le ha.1]
    exact fun x hx => ⟨hx.1, hx.2.trans_lt ha.2⟩
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := a) (f := fun x : ℝ => -log (1 - x ^ 2)) (f' := finiteAgeHazard)
    (fun x hx => by
      convert ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).log
        (den_pos (sub hx)).ne').neg) using 1
      · rfl
      · simp [finiteAgeHazard]; ring)
    (show IntervalIntegrable finiteAgeHazard volume 0 a from
      (continuousOn_const.mul continuousOn_id |>.div
        (continuousOn_const.sub (continuousOn_id.pow 2))
        (fun x hx => (den_pos (sub hx)).ne')).intervalIntegrable)
  simpa using eq

/-- On `0 ≤ a < 1`, the hazard is nonnegative and differentiable, its derivative minus its
square is `2/(1-a²) > 0`, and the division-age density equals `2a` and belongs to `[0,2)`.
The cumulative hazard diverges at age one while the density tends to two there from the left.

Sources: Derived here for Olivier, arXiv:1602.06970v2, equations (6), (9) and Theorem 4(ii). -/
theorem finiteAgeHazard_spec :
    (∀ a ∈ Ico (0 : ℝ) 1, 0 ≤ finiteAgeHazard a ∧ DifferentiableAt ℝ finiteAgeHazard a ∧
      deriv finiteAgeHazard a - finiteAgeHazard a ^ 2 = 2 / (1 - a ^ 2) ∧
      0 < deriv finiteAgeHazard a - finiteAgeHazard a ^ 2 ∧
      finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)) = 2 * a ∧
      finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)) ∈ Ico 0 2) ∧
    Tendsto (fun a => ∫ x in 0..a, finiteAgeHazard x) (𝓝[<] 1) atTop ∧
    Tendsto (fun a => finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)))
      (𝓝[<] 1) (𝓝 2) := by
  have spec (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) := den_pos ha
  have eqn (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) :
      finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)) = 2 * a := by
    rw [cumulative ha, neg_neg, exp_log (spec a ha)]
    exact div_mul_cancel₀ _ (spec a ha).ne'
  have ev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Ico 0 1 := by
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with a ha hb using ⟨hb.le, ha⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have h := ((hasDerivAt_id a).const_mul (2 : ℝ)).div
      ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).pow 2)) (spec a ha).ne'
    have de : deriv finiteAgeHazard a - finiteAgeHazard a ^ 2 = 2 / (1 - a ^ 2) := by
      rw [show deriv finiteAgeHazard a = _ from h.deriv]
      dsimp [finiteAgeHazard]
      field_simp [(spec a ha).ne']
      ring
    exact ⟨div_nonneg (mul_nonneg (by norm_num) ha.1) (spec a ha).le, h.differentiableAt,
      de, de ▸ div_pos (by norm_num) (spec a ha), eqn a ha, by
        rw [eqn a ha]; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩
  · have lim : Tendsto (fun a : ℝ => 1 - a ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ev.mono fun a ha => spec a ha⟩
      have hc : Continuous (fun a : ℝ => 1 - a ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
    exact (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp lim)).congr'
      (ev.mono fun a ha => (cumulative ha).symm)
  · have lim : Tendsto (fun a : ℝ => 2 * a) (𝓝[<] 1) (𝓝 2) := by
      have hc : Continuous (fun a : ℝ => 2 * a) := by fun_prop
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
    exact lim.congr' (ev.mono fun a ha => (eqn a ha).symm)

/-- The uniform speed law of density two on `[3/4, 5/4]`. Including or excluding endpoints
does not change Lebesgue measure.

Sources: Constructed here for specification (7) of Olivier, arXiv:1602.06970v2, p. 8. -/
noncomputable def uniformSpeed : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc (3 / 4 : ℝ) (5 / 4))

/-- The constant density two on the interval `[3/4, 5/4]` defines a probability measure.

Sources: Normalization of specification (7) of Olivier, arXiv:1602.06970v2, p. 8. -/
instance instIsProbabilityMeasureUniformSpeed : IsProbabilityMeasure uniformSpeed := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top.ne

private theorem speed_mem : ∀ᵐ v ∂uniformSpeed, v ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
  ProbabilityTheory.ae_cond_mem measurableSet_Icc

/-- The mean of the uniform speed law on `[3/4, 5/4]` equals one.

Sources: Derived here from equation (8) of Olivier, arXiv:1602.06970v2, p. 8. -/
theorem uniformSpeed_mean : (∫ v, v ∂uniformSpeed) = 1 := by
  have hu : MeasureTheory.pdf.IsUniform id (Icc (3 / 4 : ℝ) (5 / 4)) uniformSpeed :=
    ProbabilityTheory.HasLaw.id
  calc
    _ = (3 / 4 + 5 / 4 : ℝ) / 2 := hu.integral_of_Icc (by norm_num)
    _ = 1 := by norm_num

private theorem exp_recip_concave {c : ℝ} (hc : 0 < c) (hc' : c < 3 / 2) :
    StrictConcaveOn ℝ (Icc (3/4 : ℝ) (5/4)) (fun x : ℝ => exp (-c / x)) := by
  let D (x : ℝ) := exp (-c / x) * (c / x ^ 2)
  have d {x : ℝ} (hx : 0 < x) : HasDerivAt (fun y : ℝ => exp (-c / y)) (D x) x := by
    convert (((hasDerivAt_const x (-c)).div (hasDerivAt_id x) hx.ne').exp) using 1
    · rfl
    · simp [D]
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    ((continuousOn_const.div continuousOn_id fun x hx =>
      ne_of_gt (show 0 < x by linarith [hx.1])).rexp)
  intro x hx
  rw [interior_Icc] at hx
  have hx' : 0 < x := by linarith [hx.1]
  have eq : deriv (fun y : ℝ => exp (-c / y)) =ᶠ[𝓝 x] D :=
    (lt_mem_nhds hx').mono fun y hy => (d hy).deriv
  have d' : HasDerivAt D (exp (-c / x) * c * (c - 2 * x) / x ^ 4) x := by
    convert (d hx').mul ((hasDerivAt_const x c).div ((hasDerivAt_id x).pow 2)
      (pow_ne_zero _ hx'.ne')) using 1
    · rfl
    · dsimp [D]
      field_simp
      ring
  change deriv (deriv (fun y : ℝ => exp (-c / y))) x < 0
  rw [eq.deriv_eq, d'.deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (exp_pos _) hc)
    (by linarith [hx.1])) (pow_pos hx' _)

private theorem reference_test :
    (∫ a in (0 : ℝ)..1, 2 * a * exp (-(log 4 * a))) < 1 / 2 := by
  let f (a : ℝ) := 2 * a * exp (-(log 4 * a))
  let g (a : ℝ) := 2 * a - (3 / 2) * a ^ 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have gap : 0 < ∫ a in (0 : ℝ)..1, g a - f a := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hg.sub hf).intervalIntegrable _ _) _ zero_lt_one
    intro a ha
    have hlog : 0 < log 4 := log_pos (by norm_num)
    have ch := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-log 4))
      (show (0 : ℝ) ≠ -log 4 by linarith) (sub_pos.mpr ha.2) ha.1 (sub_add_cancel 1 a)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, exp_neg,
      exp_log (by norm_num : (0 : ℝ) < 4)] at ch
    rw [show a * -log 4 = -(log 4 * a) by ring] at ch
    dsimp [g, f]
    nlinarith [mul_pos ha.1 (sub_pos.mpr ch)]
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at gap
  have val : (∫ a in (0 : ℝ)..1, g a) = 1 / 2 := by
    dsimp [g]
    have c₁ : Continuous (fun a : ℝ => 2 * a) := by fun_prop
    have c₂ : Continuous (fun a : ℝ => 3 / 2 * a ^ 2) := by fun_prop
    rw [intervalIntegral.integral_sub (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  rw [val] at gap
  exact sub_pos.mp gap

/-- With last age one, hazard `2a/(1-a²)`, and speeds uniform on `[3/4,5/4]`, the two binary
Euler–Lotka equations using the hazard-derived density each have a unique positive root. The
variable-speed root `q` is strictly smaller than the fixed-speed root `r` at the mean one,
and `r < log 4`. This reverses the proposed increase under the displayed finite-age hypotheses.

Sources: Counterexample derived here for Olivier, arXiv:1602.06970v2, Theorem 4(ii), p. 8,
with equations (9)–(11). The global uniform continuity in §2.1 is not a finite-age hypothesis
satisfied by this unbounded hazard. -/
theorem finiteAge_counterexample :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    let ψ := fun a => finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x))
    ∃ q r : ℝ, 0 < q ∧ q < r ∧ r < log 4 ∧
      (∀ s > 0, renewal μ ψ uniformSpeed s = 1 / 2 ↔ s = q) ∧
      (∀ s > 0, renewal μ ψ (Measure.dirac 1) s = 1 / 2 ↔ s = r) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let w := fun a : ℝ => 2 * a
  have ha : ∀ᵐ a ∂μ, a ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have ha₀ := ha.mono fun a h => h.1
  have wi : Integrable w μ := (continuous_const.mul continuous_id).integrableOn_Ioc
  have wn : 0 ≤ᵐ[μ] w := ha₀.mono fun a h => (mul_pos (by norm_num) h).le
  have wm : (∫ a, w a ∂μ) = 1 := by
    change (∫ a in Ioc (0 : ℝ) 1, 2 * a) = 1
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  have : NeZero μ := ⟨fun h => by simp [h] at wm⟩
  have hp : ∀ᵐ v ∂uniformSpeed, 0 < v := speed_mem.mono fun v h => by linarith [h.1]
  have hv1 : ∀ᵐ v ∂Measure.dirac (1 : ℝ), 0 < v := by simp
  have ref := renewal_roots wi wn wm ha₀ hv1
  have mix := renewal_roots wi wn wm ha₀ hp
  obtain ⟨r, ⟨hr, hrf⟩, hur⟩ := ref.2
  obtain ⟨q, ⟨hq, hqf⟩, huq⟩ := mix.2
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have atLog : renewal μ w (Measure.dirac 1) (log 4) < 1 / 2 := by
    rw [fixed_eq wi wn ha₀ zero_lt_one hlog.le]
    simpa only [div_one, μ, w, intervalIntegral.integral_of_le zero_le_one] using reference_test
  have hr4 : r < log 4 := by
    by_contra! ge
    have h := ref.1.antitoneOn hlog.le hr.le ge
    linarith
  have hr3 : r < 3 / 2 := by
    have log4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have vi : Integrable id uniformSpeed := (integrable_const (2 : ℝ)).mono' (by fun_prop)
    (speed_mem.mono fun v h => by
      change ‖v‖ ≤ 2
      rw [Real.norm_of_nonneg (by linarith [h.1])]
      linarith [h.2])
  have nc : ¬id =ᵐ[uniformSpeed] fun _ => ∫ v, v ∂uniformSpeed := by
    rw [uniformSpeed_mean]
    intro he
    have hn : ∀ᵐ v ∂uniformSpeed, v ≠ 1 :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le (volume.ae_ne (1 : ℝ))
    obtain ⟨v, heq, hne⟩ := (he.and hn).exists
    exact hne heq
  have atR : renewal μ w uniformSpeed r < renewal μ w (Measure.dirac 1) r := by
    have hi := kernelInt wi wn ha₀ hp hr.le
    rw [asProduct, integral_prod _ hi, fixed_eq wi wn ha₀ zero_lt_one hr.le]
    simp only [div_one]
    have hfi : Integrable (fun a => w a * exp (-(r * a))) μ :=
      ((continuous_const.mul continuous_id).mul (continuous_const.mul continuous_id).neg.rexp
        ).integrableOn_Ioc
    have hlt : ∀ᵐ a ∂μ, (∫ v, w a * exp (-(r * a) / v) ∂uniformSpeed) <
        w a * exp (-(r * a)) := by
      filter_upwards [ha] with a ha'
      have hc := mul_pos hr ha'.1
      have hc' : r * a < 3 / 2 := (mul_le_of_le_one_right hr.le ha'.2).trans_lt hr3
      let g (v : ℝ) := exp (-(r * a) / v)
      have gc : ContinuousOn g (Icc (3 / 4 : ℝ) (5 / 4)) :=
        (continuousOn_const.div continuousOn_id fun v h =>
          ne_of_gt (show 0 < v by linarith [h.1])).rexp
      have gi : Integrable (g ∘ id) uniformSpeed := (integrable_const (1 : ℝ)).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.div measurable_id)
          ).aestronglyMeasurable) (hp.mono fun v hv => by
            change ‖exp (-(r * a) / v)‖ ≤ 1
            rw [Real.norm_of_nonneg (exp_pos _).le]
            exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hv.le))
      have gap := (exp_recip_concave hc hc').ae_eq_const_or_lt_map_average gc isClosed_Icc
        speed_mem vi gi
      simp only [average_eq_integral] at gap
      have hh := gap.resolve_left nc
      rw [integral_const_mul]
      apply mul_lt_mul_of_pos_left _ (mul_pos (by norm_num) ha'.1)
      simpa only [id_eq, uniformSpeed_mean, div_one] using hh
    have hle := hlt.mono fun _ h => h.le
    apply lt_of_le_of_ne (integral_mono_ae hi.integral_prod_left hfi hle)
    intro he
    obtain ⟨a, h, e⟩ := (hlt.and ((integral_eq_iff_of_ae_le hi.integral_prod_left hfi hle).mp
      he)).exists
    exact h.ne e
  have hqr : q < r := by
    by_contra! h
    have h' := mix.1.antitoneOn hr.le hq.le h
    linarith
  have same (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : ℝ) :
      renewal μ (fun a => finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x))) ρ s =
        renewal μ w ρ s := by
    apply integral_congr_ae
    have eq : ∀ᵐ a ∂μ, finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)) = w a := by
      filter_upwards [ha, ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with a h hne
      exact (finiteAgeHazard_spec.1 a ⟨h.1.le, lt_of_le_of_ne h.2 hne⟩).2.2.2.2.1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae eq] with p he
    exact congrArg (· * exp (-(s * (p.1 / p.2)))) he
  refine ⟨q, r, hq, hqr, hr4, ?_, ?_⟩
  · intro s hs
    rw [same]
    exact ⟨fun h => huq s ⟨hs, h⟩, fun h => h ▸ hqf⟩
  · intro s hs
    rw [same]
    exact ⟨fun h => hur s ⟨hs, h⟩, fun h => h ▸ hrf⟩

end CellAging
