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
theorem renewal_roots {μ ρ : Measure ℝ} [IsProbabilityMeasure ρ] {ψ : ℝ → ℝ}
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
    ((hi.aestronglyMeasurable.comp_fst).mul (by fun_prop))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae hv]
    with p hp h1 h2
  rw [Real.norm_of_nonneg (mul_nonneg hp (exp_pos _).le)]
  exact mul_le_of_le_one_right hp (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hr h1.le)) h2.le))

private theorem asProduct (μ ρ : Measure ℝ) (ψ : ℝ → ℝ) (r : ℝ) : renewal μ ψ ρ r =
    ∫ p : ℝ × ℝ, ψ p.1 * exp (-(r * p.1) / p.2) ∂μ.prod ρ := by
  simp only [renewal, discountedMass, mul_div_assoc, neg_div]

private theorem fixed_eq {μ : Measure ℝ} {ψ : ℝ → ℝ} (hi : Integrable ψ μ)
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
    simpa using hl.trans_le h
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

end CellAging
