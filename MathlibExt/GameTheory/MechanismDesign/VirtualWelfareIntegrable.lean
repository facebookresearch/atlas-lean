/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Expected revenue as expected virtual surplus for integrable densities

`VirtualValuation` and `VirtualWelfare` prove Myerson's revenue identities (4.10) and (4.12)
for values with a continuous positive density. This file proves them for a density `f` that is
only integrable on `[a, b]`, `a ≤ b`, with `∫_a^b f = 1`: it may be discontinuous and unbounded,
and the lower endpoint `a` may be positive. With `F t = ∫_a^t f`, an incentive-compatible
single-parameter mechanism `(Q, P)` on `[a, b]` satisfies

`∫_a^b P f = ∫_a^b (t f(t) - (1 - F t)) Q(t) dt - U(a)`

with no positivity assumption (`integral_payment_mul_density_eq_of_integrable`); for a signed
`f` this is an identity of weighted integrals, and it reads as expected payment for `f ≥ 0`.
When `f ≠ 0` almost everywhere, the integrand is `φ Q f` for Myerson's virtual value `φ`, and
only the almost-everywhere class of `φ` matters (`integral_payment_mul_density_eq_of_ae`).
Summing over i.i.d. bidders gives (4.12) (`integral_sum_payment_eq_of_integrable`).

The continuous case integrates by parts off the countable discontinuity set of `Q`; for an
integrable density that argument is unavailable, and the proof exchanges the order of integration
over the triangle `s ≤ t` instead (`integral_primitive_mul_eq`), as in Myerson's (4.10).

## Main results

* `integral_primitive_mul_eq`: `∫_a^b (∫_a^t g) f(t) dt = ∫_a^b g(s) (∫_s^b f) ds`.
* `integral_payment_mul_density_eq_of_integrable`, `integral_payment_mul_density_eq_of_ae`: the
  one-bidder identity (4.10).
* `densityLaw`, `isProbabilityMeasure_densityLaw`, `ae_densityLaw_mem_Icc`,
  `densityLaw_singleton`, `integral_densityLaw_eq_interval`: the value law with density `f` on
  `[a, b]`.
* `integrable_of_ae_eq_virtualValue`: the virtual value is integrable under the density law,
  even when it is unbounded below near `a`.
* `integral_sum_payment_eq_of_integrable`: the identity (4.12) for i.i.d. bidders.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, (4.10) and
  (4.12).
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open Set MeasureTheory Filter

/-- **Integrating a primitive against a density** (Fubini on the triangle `s ≤ t`). Let
`a ≤ b`. If `g` and `f` are integrable on `(a, b]`, then the oriented interval integrals satisfy
`∫_a^b (∫_a^t g) f(t) dt = ∫_a^b g(s) (∫_s^b f) ds`. -/
theorem integral_primitive_mul_eq {a b : ℝ} (hab : a ≤ b) {g f : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b)) (hf : IntegrableOn f (Ioc a b)) :
    ∫ t in a..b, (∫ s in a..t, g s) * f t = ∫ s in a..b, g s * ∫ t in s..b, f t := by
  set μ := volume.restrict (Ioc a b) with hμ
  set K : ℝ → ℝ → ℝ := fun s t => if s ≤ t then g s * f t else 0 with hKdef
  have hK : Integrable (Function.uncurry K) (μ.prod μ) := by
    have h1 : Integrable (fun z : ℝ × ℝ => g z.1 * f z.2) (μ.prod μ) := hg.mul_prod hf
    have h2 := h1.indicator (measurableSet_le measurable_fst measurable_snd)
    refine h2.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z.1 ≤ z.2
    · simp [Function.uncurry, hKdef, hz]
    · simp [Function.uncurry, hKdef, hz]
  have hswap := integral_integral_swap hK
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hL : EqOn (fun t => (∫ s in a..t, g s) * f t) (fun t => ∫ s, K s t ∂μ) (Ioc a b) := by
    intro t ht
    simp only
    rw [intervalIntegral.integral_of_le ht.1.le]
    have e : (fun s => K s t) = fun s => (Iic t).indicator g s * f t := by
      funext s
      by_cases hs : s ≤ t <;> simp [hKdef, hs]
    rw [e, integral_mul_const, hμ, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
      inf_eq_right.mpr ht.2]
  have hR : EqOn (fun s => g s * ∫ t in s..b, f t) (fun s => ∫ t, K s t ∂μ) (Ioc a b) := by
    intro s hs
    simp only
    rw [intervalIntegral.integral_of_le hs.2]
    have e : (fun t => K s t) = fun t => g s * (Ici s).indicator f t := by
      funext t
      by_cases ht : s ≤ t <;> simp [hKdef, ht]
    rw [e, integral_const_mul, hμ, setIntegral_indicator measurableSet_Ici]
    have hset : Ioc a b ∩ Ici s = Icc s b := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩
    rw [hset, integral_Icc_eq_integral_Ioc]
  rw [setIntegral_congr_fun measurableSet_Ioc hL, setIntegral_congr_fun measurableSet_Ioc hR]
  exact hswap.symm


/-- **Bounded measurable times integrable.** Let `a ≤ b`. If `f` is integrable on `(a, b]` and
`g` is almost everywhere strongly measurable on `(a, b]` with `‖g t‖ ≤ C` for `t ∈ (a, b]`, then
`g f` is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_bdd_mul {a b : ℝ} (hab : a ≤ b) {g f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b)) (hg : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    {C : ℝ} (hC : ∀ t ∈ Ioc a b, ‖g t‖ ≤ C) :
    IntervalIntegrable (fun t => g t * f t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.bdd_mul hf hg (c := C) ((ae_restrict_mem measurableSet_Ioc).mono hC)

/-- **Myerson's revenue identity (4.10) for an integrable density.** Let `a ≤ b`, let `f` be
integrable on `[a, b]` with `∫_a^b f = 1` (no continuity or positivity is assumed), and let
`(Q, P)` be incentive compatible on `[a, b]`. With `F t = ∫_a^t f`, the payment weighted by `f`
equals `Q` integrated against the virtual-surplus density `t f(t) - (1 - F t)`, minus the
utility of the lowest type: `∫_a^b P f = ∫_a^b (t f(t) - (1 - F t)) Q(t) dt - U a`. For a
signed `f` this is an identity of weighted integrals; when moreover `f ≥ 0`, so that `f` is a
probability density, the left side is the expected payment. Where `f t ≠ 0` the integrand is
`φ(t) Q(t) f(t)` with Myerson's virtual value `φ` (`virtualValue_mul_density`). -/
theorem integral_payment_mul_density_eq_of_integrable {Q P f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfi : IntegrableOn f (Icc a b)) (hf1 : ∫ t in a..b, f t = 1)
    (h : IsIncentiveCompatibleOn Q P a b) :
    ∫ t in a..b, P t * f t =
      (∫ t in a..b, (t * f t - (1 - ∫ s in a..t, f s)) * Q t) - truthfulUtility Q P a := by
  have hQm := h.allocation_monotoneOn
  set Qt : ℝ → ℝ := fun x => Q (projIcc a b hab x) with hQt
  have hQtmono : Monotone Qt := fun x y hxy =>
    hQm (projIcc a b hab x).2 (projIcc a b hab y).2 (monotone_projIcc hab hxy)
  have hQeq : EqOn Q Qt (Icc a b) := fun x hx => by simp [hQt, projIcc_of_mem hab hx]
  set C : ℝ := max |Q a| |Q b| with hC
  have hQtb : ∀ x, ‖Qt x‖ ≤ C := by
    intro x
    have hlo : Q a ≤ Qt x := by
      simp only [hQt]
      exact hQm ⟨le_rfl, hab⟩ (projIcc a b hab x).2 (projIcc a b hab x).2.1
    have hhi : Qt x ≤ Q b := by
      simp only [hQt]
      exact hQm (projIcc a b hab x).2 ⟨hab, le_rfl⟩ (projIcc a b hab x).2.2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := neg_abs_le (Q a)
      have := le_max_left |Q a| |Q b|
      linarith
    · have := le_abs_self (Q b)
      have := le_max_right |Q a| |Q b|
      linarith
  have hQtm : Measurable Qt := hQtmono.measurable
  have hQtint : ∀ u v, IntervalIntegrable Qt volume u v := fun u v => hQtmono.intervalIntegrable
  have hfIoc : IntegrableOn f (Ioc a b) := hfi.mono_set Ioc_subset_Icc_self
  have hfii : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hfIoc
  set G : ℝ → ℝ := fun x => ∫ s in a..x, Qt s with hG
  set F : ℝ → ℝ := fun x => ∫ s in a..x, f s with hF
  have hGc : Continuous G := intervalIntegral.continuous_primitive hQtint a
  -- bounds on `[a, b]`
  set M : ℝ := max |a| |b| with hM
  have hxM : ∀ x ∈ Ioc a b, |x| ≤ M := fun x hx => abs_le_max_abs_abs hx.1.le hx.2
  have hGb : ∀ x ∈ Ioc a b, ‖G x‖ ≤ C * (b - a) := by
    intro x hx
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x)
      (f := Qt) (C := C) (fun y _ => hQtb y)
    rw [abs_of_nonneg (sub_nonneg.2 hx.1.le)] at this
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hQtb a)
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hC0)
  have hi1 : IntervalIntegrable (fun t => t * Qt t * f t) volume a b :=
    intervalIntegrable_bdd_mul hab hfIoc
      ((measurable_id.mul hQtm).aestronglyMeasurable) (C := M * C) (fun t ht => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hxM t ht) (hQtb t) (norm_nonneg _) ((abs_nonneg _).trans (hxM t ht)))
  have hi2 : IntervalIntegrable (fun t => G t * f t) volume a b :=
    intervalIntegrable_bdd_mul hab hfIoc hGc.aestronglyMeasurable hGb
  have hi3 : IntervalIntegrable (fun t => truthfulUtility Q P a * f t) volume a b :=
    hfii.const_mul _
  -- Fubini: `∫ G f = ∫ Qt (1 - F)`
  have hfub : ∫ t in a..b, G t * f t = ∫ s in a..b, Qt s * (1 - F s) := by
    have h0 := integral_primitive_mul_eq hab (g := Qt) (f := f)
      ((hQtint a b).def'.mono_set (by rw [uIoc_of_le hab])) hfIoc
    rw [h0]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    simp only [hF]
    congr 1
    have hfas : IntervalIntegrable f volume a s :=
      hfii.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)
    have := intervalIntegral.integral_add_adjacent_intervals hfas
      (hfii.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl))
    rw [hf1] at this
    linarith
  have hi4 : IntervalIntegrable (fun s => Qt s * (1 - F s)) volume a b := by
    have hFc : ContinuousOn F (uIcc a b) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (show IntegrableOn f (uIcc a b) by rw [uIcc_of_le hab]; exact hfi)
      exact this
    exact (hQtint a b).mul_continuousOn (continuousOn_const.sub hFc)
  -- the left side
  have hL : ∫ t in a..b, P t * f t =
      (∫ t in a..b, t * Qt t * f t) - (∫ t in a..b, G t * f t) -
        ∫ t in a..b, truthfulUtility Q P a * f t := by
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have hGt : ∫ x in a..t, Q x = G t := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ht.1] at hx
      exact hQeq ⟨hx.1, hx.2.trans ht.2⟩
    rw [h.payment_formula ht, hGt, ← hQeq ht]
    ring
  -- the right side
  have hR : ∫ t in a..b, (t * f t - (1 - ∫ s in a..t, f s)) * Q t =
      (∫ t in a..b, t * Qt t * f t) - ∫ s in a..b, Qt s * (1 - F s) := by
    rw [← intervalIntegral.integral_sub hi1 hi4]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [hF]
    rw [← hQeq ht]
    ring
  rw [hL, hR, hfub, intervalIntegral.integral_const_mul, hf1]
  ring

/-- **The revenue identity with an a.e. virtual value.** Under the hypotheses of
`integral_payment_mul_density_eq_of_integrable`, if moreover `f ≠ 0` almost everywhere on
`[a, b]` and `ψ` agrees almost everywhere on `[a, b]` with Myerson's virtual value, then
`∫_a^b P f = ∫_a^b ψ Q f - U a` (in particular `a ≤ b`). Only the almost-everywhere class of
the virtual value matters: if a nondecreasing representative exists, it may be used for `ψ`.
One need not exist: the density `3/4` on `[0, 1]` and `1/4` on `(1, 2]` has virtual value
`2t - 4/3` up to `1` and `2t - 2` after it, a drop between sets of positive measure. -/
theorem integral_payment_mul_density_eq_of_ae {Q P f ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), f t ≠ 0)
    (hf1 : ∫ t in a..b, f t = 1)
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc a b)), ψ t = virtualValue f a b hf1 t)
    (h : IsIncentiveCompatibleOn Q P a b) :
    ∫ t in a..b, P t * f t = (∫ t in a..b, ψ t * Q t * f t) - truthfulUtility Q P a := by
  rw [integral_payment_mul_density_eq_of_integrable hab hfi hf1 h]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 (hf0.and hψ)
  filter_upwards [h1] with t ht htI
  rw [uIoc_of_le hab] at htI
  obtain ⟨hft, hψt⟩ := ht (Ioc_subset_Icc_self htI)
  rw [hψt, mul_right_comm, virtualValue_mul_density hf1 hft]

/-! ### Independent bidders with a common integrable density -/

/-- The value law with density `f` on `[a, b]`: the value law of `SingleParameter` for one
bidder, that is Lebesgue measure on `[a, b]` with density `max (f t) 0`. It is a probability
measure under the hypotheses of `isProbabilityMeasure_densityLaw`, not in general: for `a > b`
it is the zero measure. -/
noncomputable abbrev densityLaw (f : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  valueLaw (fun _ : Unit => f) (fun _ => a) (fun _ => b) ()

/-- Let `a ≤ b`. The density law is a probability measure when `f ≥ 0` almost everywhere on
`[a, b]`, `f` is integrable there and `∫_a^b f = 1`. -/
theorem isProbabilityMeasure_densityLaw {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ f t)
    (hf1 : ∫ t in a..b, f t = 1) : IsProbabilityMeasure (densityLaw f a b) := by
  refine ⟨?_⟩
  change ((volume.restrict (Icc a b)).withDensity fun t => ENNReal.ofReal (f t)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfi hf0, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, hf1, ENNReal.ofReal_one]

/-- The density law is carried by `[a, b]`. -/
theorem ae_densityLaw_mem_Icc {f : ℝ → ℝ} {a b : ℝ} : ∀ᵐ s ∂(densityLaw f a b), s ∈ Icc a b := by
  refine ae_iff.mpr ?_
  have h0 : (volume.restrict (Icc a b)) (Icc a b)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  exact withDensity_absolutelyContinuous _ _ h0

/-- The density law has no atoms. -/
theorem densityLaw_singleton {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) : densityLaw f a b {c} = 0 := by
  have h0 : (volume.restrict (Icc a b)) {c} = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
  exact withDensity_absolutelyContinuous _ _ h0

/-- **Integrating against the density law is integrating against the density.** Let `a ≤ b`.
If `f` is integrable on `[a, b]` and `f ≥ 0` almost everywhere there, then for every real
integrand `h`, `∫ h ∂(densityLaw f a b) = ∫_a^b h f`. -/
theorem integral_densityLaw_eq_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ f t)
    (h : ℝ → ℝ) : ∫ s, h s ∂(densityLaw f a b) = ∫ s in a..b, h s * f s := by
  have hAE : AEMeasurable (fun t => ENNReal.ofReal (f t)) (volume.restrict (Icc a b)) :=
    hfi.aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ s ∂(volume.restrict (Icc a b)), ENNReal.ofReal (f s) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change ∫ s, h s ∂((volume.restrict (Icc a b)).withDensity fun t => ENNReal.ofReal (f t)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hAE htop]
  have hae : ∀ᵐ s ∂(volume.restrict (Icc a b)),
      (ENNReal.ofReal (f s)).toReal • h s = h s * f s := by
    filter_upwards [hf0] with s hs
    rw [ENNReal.toReal_ofReal hs, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- **The virtual value is integrable under the density law.** Let `a ≤ b`. If `ψ` agrees almost
everywhere on `[a, b]` with the virtual value of a density `f` that is integrable on `[a, b]`,
positive almost everywhere there and integrates to `1`, then `ψ` is integrable under the
density law. No boundedness of `ψ` is needed; the virtual value may tend to `-∞` at `a`. -/
theorem integrable_of_ae_eq_virtualValue {f ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1)
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc a b)), ψ t = virtualValue f a b hf1 t) :
    Integrable ψ (densityLaw f a b) := by
  -- Proof: `ψ f = t f - (1 - F)` almost everywhere on `[a, b]`, and the right side is
  -- integrable there.
  have hAE : AEMeasurable (fun t => ENNReal.ofReal (f t)) (volume.restrict (Icc a b)) :=
    hfi.aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ s ∂(volume.restrict (Icc a b)), ENNReal.ofReal (f s) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  change Integrable ψ ((volume.restrict (Icc a b)).withDensity fun t => ENNReal.ofReal (f t))
  rw [integrable_withDensity_iff_integrable_smul₀' hAE htop]
  -- the integrand `t f - (1 - F)` is integrable on `[a, b]`
  have hFc : ContinuousOn (fun t => ∫ s in a..t, f s) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (show IntegrableOn f (uIcc a b) by rw [uIcc_of_le hab]; exact hfi)
    rwa [uIcc_of_le hab] at this
  have h1 : Integrable (fun t => t * f t) (volume.restrict (Icc a b)) :=
    Integrable.bdd_mul hfi (continuous_id.aestronglyMeasurable) (c := max |a| |b|)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs ht.1 ht.2)
  have h2 : Integrable (fun t => 1 - ∫ s in a..t, f s) (volume.restrict (Icc a b)) :=
    (continuousOn_const.sub hFc).integrableOn_Icc
  refine (h1.sub h2).congr ?_
  filter_upwards [hf0, hψ] with t ht hψt
  rw [ENNReal.toReal_ofReal ht.le, smul_eq_mul, hψt, mul_comm,
    virtualValue_mul_density hf1 ht.ne']
  rfl

/-- **Myerson's revenue identity (4.12) for i.i.d. values with an integrable density.** Let
`m` bidders have i.i.d. values with a density `f` that is integrable on `[a, b]`, `a < b`,
positive almost everywhere there and integrates to `1` (no continuity is assumed), and let `ψ`
be any function equal almost everywhere on `[a, b]` to Myerson's virtual
value (for example the virtual value itself). For a mechanism `(p, x)` with measurable
allocations in `[0, 1]`, payments integrable jointly and in every legal own-report slice, and
Bayesian incentive compatible interim rules on `[a, b]`, expected revenue is expected
`ψ`-surplus minus the lowest types' utilities. -/
theorem integral_sum_payment_eq_of_integrable {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfi : IntegrableOn f (Icc a b)) (hf0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) {ψ : ℝ → ℝ}
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc a b)), ψ t = virtualValue f a b hf1 t) {m : ℕ}
    {p x : (Fin m → ℝ) → Fin m → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi fun _ : Fin m => densityLaw f a b))
    (_hxs : ∀ i, ∀ s ∈ Icc a b, Integrable (fun t => x (Function.update t i s) i)
      (Measure.pi fun _ : Fin m => densityLaw f a b))
    (hIC : ∀ i, IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi fun _ : Fin m => densityLaw f a b) p i)
      (interimPayment (Measure.pi fun _ : Fin m => densityLaw f a b) x i) a b) :
    ∫ t, ∑ i, x t i ∂(Measure.pi fun _ : Fin m => densityLaw f a b) =
      ∫ t, ∑ i, ψ (t i) * p t i ∂(Measure.pi fun _ : Fin m => densityLaw f a b) -
        ∑ i, truthfulUtility (interimAlloc (Measure.pi fun _ : Fin m => densityLaw f a b) p i)
          (interimPayment (Measure.pi fun _ : Fin m => densityLaw f a b) x i) a := by
  set μ := Measure.pi fun _ : Fin m => densityLaw f a b with hμ
  have hf0' : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ f t := hf0.mono fun _ h => h.le
  have := isProbabilityMeasure_densityLaw hab.le hfi hf0' hf1
  have hψi := integrable_of_ae_eq_virtualValue hab.le hfi hf0 hf1 hψ
  have hgint : ∀ i, Integrable (fun t => ψ (t i) * p t i) μ := fun i =>
    ((measurePreserving_eval (fun _ : Fin m => densityLaw f a b) i).integrable_comp_of_integrable
      hψi).mul_bdd (hpm i).aestronglyMeasurable (c := 1) (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hp t i).1], (hp t i).2⟩)
  have hpay : ∀ i, (∫ t, x t i ∂μ) =
      ∫ s in a..b, interimPayment μ x i s * f s := by
    intro i
    have hmarg := integral_eq_integral_integral_update (fun _ : Fin m => densityLaw f a b) i
      (hx i)
    exact hmarg.trans (integral_densityLaw_eq_interval hab.le hfi hf0' _)
  have hvirt : ∀ i, (∫ s in a..b, ψ s * interimAlloc μ p i s * f s) =
      ∫ t, ψ (t i) * p t i ∂μ := by
    intro i
    have hmarg := integral_eq_integral_integral_update (fun _ : Fin m => densityLaw f a b) i
      (hgint i)
    have hbridge := integral_densityLaw_eq_interval hab.le hfi hf0'
      (fun s => ψ s * interimAlloc μ p i s)
    have hinner : ∀ s : ℝ, (∫ t, (fun t => ψ (t i) * p t i) (Function.update t i s) ∂μ) =
        ψ s * interimAlloc μ p i s := by
      intro s
      have hred : ∀ t : Fin m → ℝ, ψ ((Function.update t i s) i) * p (Function.update t i s) i =
          ψ s * p (Function.update t i s) i := by
        intro t
        rw [show (Function.update t i s) i = s by simp [Function.update]]
      exact (integral_congr_ae (ae_of_all _ hred)).trans (integral_const_mul _ _)
    have hEq : (∫ s, ψ s * interimAlloc μ p i s ∂(densityLaw f a b)) =
        ∫ t, ψ (t i) * p t i ∂μ :=
      (integral_congr_ae (ae_of_all _ (fun s => (hinner s).symm))).trans hmarg.symm
    exact hbridge.symm.trans hEq
  have hper : ∀ i, (∫ t, x t i ∂μ) = (∫ t, ψ (t i) * p t i ∂μ) -
      truthfulUtility (interimAlloc μ p i) (interimPayment μ x i) a := by
    intro i
    rw [hpay i, integral_payment_mul_density_eq_of_ae hab.le hfi (hf0.mono fun _ h => h.ne')
      hf1 hψ (hIC i), hvirt i]
  rw [integral_finsetSum Finset.univ (fun i _ => hx i),
    integral_finsetSum Finset.univ (fun i _ => hgint i), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => hper i

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
