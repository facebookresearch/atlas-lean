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

private theorem positiveTime {μ ρ : Measure ℝ} [SFinite ρ]
    (ha : ∀ᵐ a ∂μ, 0 < a) (hv : ∀ᵐ v ∂ρ, 0 < v) :
    ∀ᵐ p ∂μ.prod ρ, 0 < p.1 / p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hv] with p hp hq using div_pos hp hq

/-- Suppose the age weight is integrable, almost everywhere nonnegative, has integral one,
and ages are positive almost everywhere. For an independent probability law on speeds with
almost surely positive speeds, the renewal transform is strictly decreasing on nonnegative
rates and the Euler–Lotka equation has exactly one positive solution.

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

/-- For a measurable nonnegative nonincreasing age density of integral one on the positive
half-line, variability strictly lowers the positive Euler–Lotka root. Speeds have a probability
law supported in a closed interval with positive lower endpoint, are integrable, and are not
almost surely equal to their mean. The two rates solve the fixed-mean and mixed equations,
respectively. A finite-age density may be extended by zero past its last age.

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
        (den_pos (sub hx)).ne').neg) using 1 <;> simp [finiteAgeHazard] <;> ring)
    (show IntervalIntegrable finiteAgeHazard volume 0 a from
      (continuousOn_const.mul continuousOn_id |>.div
        (continuousOn_const.sub (continuousOn_id.pow 2))
        (fun x hx => (den_pos (sub hx)).ne')).intervalIntegrable)
  simpa using eq

/-- On `0 ≤ a < 1`, the hazard is nonnegative and differentiable, its derivative minus its
square is `2/(1-a²) > 0`, and the corresponding division-age density is `2a`. The cumulative
hazard diverges at age one while the density tends to two there from the left.

Sources: Derived here for Olivier, arXiv:1602.06970v2, equations (6), (9) and Theorem 4(ii). -/
theorem finiteAgeHazard_spec :
    (∀ a ∈ Ico (0 : ℝ) 1, 0 ≤ finiteAgeHazard a ∧ DifferentiableAt ℝ finiteAgeHazard a ∧
      deriv finiteAgeHazard a - finiteAgeHazard a ^ 2 = 2 / (1 - a ^ 2) ∧
      0 < deriv finiteAgeHazard a - finiteAgeHazard a ^ 2 ∧
      finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)) = 2 * a) ∧
    Tendsto (fun a => ∫ x in 0..a, finiteAgeHazard x) (𝓝[<] 1) atTop ∧
    Tendsto (fun a => finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)))
      (𝓝[<] 1) (𝓝 2) := by
  have spec (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) := den_pos ha
  have eqn (a : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) :
      finiteAgeHazard a * exp (-(∫ x in 0..a, finiteAgeHazard x)) = 2 * a := by
    rw [cumulative ha, neg_neg, exp_log (spec a ha)]
    exact div_mul_cancel₀ _ (spec a ha).ne'
  have ev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Ico 0 1 := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with a ha hb using ⟨hb.le, ha⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have h := ((hasDerivAt_id a).const_mul (2 : ℝ)).div
      ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).pow 2)) (spec a ha).ne'
    have de : deriv finiteAgeHazard a - finiteAgeHazard a ^ 2 = 2 / (1 - a ^ 2) := by
      rw [show deriv finiteAgeHazard a = _ from h.deriv]
      dsimp [finiteAgeHazard]
      field_simp [(spec a ha).ne']
      <;> ring
    exact ⟨div_nonneg (mul_nonneg (by norm_num) ha.1) (spec a ha).le, h.differentiableAt,
      de, de ▸ div_pos (by norm_num) (spec a ha), eqn a ha⟩
  · have lim : Tendsto (fun a : ℝ => 1 - a ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ev.mono fun a ha => spec a ha⟩
      simpa using ((continuous_const.sub (continuous_id.pow 2)).continuousAt
        (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp lim)).congr'
      (ev.mono fun a ha => (cumulative ha).symm)
  · have lim : Tendsto (fun a : ℝ => 2 * a) (𝓝[<] 1) (𝓝 2) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.mul continuous_id).continuousAt (x := (1 : ℝ))).tendsto)
    exact lim.congr' (ev.mono fun a ha => (eqn a ha).symm)

/-- The uniform speed law of density two on `[3/4, 5/4]`. Including or excluding endpoints
does not change Lebesgue measure.

Sources: Constructed here for specification (7) of Olivier, arXiv:1602.06970v2, p. 8. -/
noncomputable def uniformSpeed : Measure ℝ :=
  (2 : ℝ≥0∞) • volume.restrict (Ioc (3 / 4 : ℝ) (5 / 4))

open scoped ENNReal in
private theorem uniform_prob : IsProbabilityMeasure uniformSpeed := by
  constructor
  norm_num [uniformSpeed, Measure.smul_apply, Measure.restrict_apply, Real.volume_Ioc,
    ENNReal.ofReal_div_of_pos]

private theorem speed_mem : ∀ᵐ v ∂uniformSpeed, v ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
  ae_smul_measure ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono
    fun _ h => Ioc_subset_Icc_self h) (2 : ℝ≥0∞)

/-- The mean of the uniform speed law on `[3/4, 5/4]` equals one.

Sources: Derived here from equation (8) of Olivier, arXiv:1602.06970v2, p. 8. -/
theorem uniformSpeed_mean : (∫ v, v ∂uniformSpeed) = 1 := by
  rw [uniformSpeed, integral_smul_measure, ← intervalIntegral.integral_of_le
    (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4), integral_id]
  norm_num

private theorem exp_recip_concave {c : ℝ} (hc : 0 < c) (hc' : c < 3 / 2) :
    StrictConcaveOn ℝ (Icc (3/4 : ℝ) (5/4)) (fun x : ℝ => exp (-c / x)) := by
  let D (x : ℝ) := exp (-c / x) * (c / x ^ 2)
  have d {x : ℝ} (hx : 0 < x) : HasDerivAt (fun y : ℝ => exp (-c / y)) (D x) x := by
    convert (((hasDerivAt_const x (-c)).div (hasDerivAt_id x) hx.ne').exp) using 1
    simp [D]
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    ((continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (by linarith [hx.1])).rexp)
  intro x hx
  rw [interior_Icc] at hx
  have hx' : 0 < x := by linarith [hx.1]
  have eq : deriv (fun y : ℝ => exp (-c / y)) =ᶠ[𝓝 x] D :=
    (gt_mem_nhds hx').mono fun y hy => (d hy).deriv
  have d' : HasDerivAt D (exp (-c / x) * c * (c - 2 * x) / x ^ 4) x := by
    convert (d hx').mul ((hasDerivAt_const x c).div ((hasDerivAt_id x).pow 2)
      (pow_ne_zero _ hx'.ne')) using 1
    dsimp [D]
    field_simp
    <;> ring
  change deriv (deriv _) x < 0
  rw [eq.deriv_eq, d'.deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (exp_pos _) hc)
    (by linarith [hx.1])) (pow_pos hx' _)

end CellAging
