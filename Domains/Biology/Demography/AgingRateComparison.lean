/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.AgingRateVariability
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Comparing the averaged characteristic functions

The Jensen comparison is in *speed*, not in age or reciprocal speed. The
finite right endpoint of the age distribution matters if one integrates its
curvature formula by parts.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, §2.2.2 and Theorem 4.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Domains.Biology.Demography.AgingRateVariability

/-- Nonnegative growth and positive speeds bound the discount by one on the
product probability law. This rules out a totalized integral in Euler–Lotka.

Derived here using the almost-sure bounds on age and speed.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eqs. (10)–(11). -/
theorem integrable_discountAt_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (growth : ℝ) (hg : 0 ≤ growth)
    (hμ : ∀ᵐ a ∂μ, 0 ≤ a) (hν : ∀ᵐ v ∂ν, 0 < v) :
    Integrable (fun z : ℝ × ℝ => discountAt growth z.1 z.2) (μ.prod ν) := by
  have hm : Measurable (fun z : ℝ × ℝ => discountAt growth z.1 z.2) := by
    unfold discountAt
    exact ((measurable_const.mul measurable_fst).div measurable_snd).neg.exp
  have hP : ∀ᵐ z : ℝ × ℝ ∂μ.prod ν, 0 ≤ z.1 ∧ 0 < z.2 :=
    (Measure.ae_prod_iff_ae_ae
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).2
      (hμ.mono fun _ ha => hν.mono fun _ hv => ⟨ha, hv⟩)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hP] with z hz
  rw [discountAt, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hg hz.1) hz.2.le))

/-- When the division-time exponential is integrable on the product law, the
characteristic function is its iterated age and newborn-speed integral.

Derived here from the image-measure formula and Fubini's theorem.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (11). -/
theorem characteristic_eq_integral (h : Hazard) (ν : Measure ℝ)
    [SFinite (divisionLaw h)] [SFinite ν] (growth : ℝ)
    (hi : Integrable (fun z : ℝ × ℝ => discountAt growth z.1 z.2) ((divisionLaw h).prod ν)) :
    characteristic h ν growth = 2 * ∫ v, ageTransform h growth v ∂ν := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1 / z.2) := measurable_fst.div measurable_snd
  have he : AEStronglyMeasurable (fun t : ℝ => Real.exp (-growth * id t)) (divisionTimeLaw h ν) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  unfold characteristic mgf divisionTimeLaw at *
  rw [integral_map hm.aemeasurable he]
  have hf : (fun z : ℝ × ℝ => Real.exp (-growth * id (z.1 / z.2))) =
      fun z => discountAt growth z.1 z.2 := by
    funext z
    simp [discountAt, neg_mul, mul_div_assoc]
  rw [hf, integral_prod_symm _ hi]
  rfl

/-- Comparison of positive roots by evaluating the first characteristic at the
root of the reference. A smaller characteristic value at that point gives a
smaller first root, and similarly for the reverse comparison.

Derived here from strict decrease, with no assumption about how the
characteristic was calculated.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, proof of Theorem 4. -/
theorem root_order (F : ℝ → ℝ) {r s : ℝ} (hF : StrictAntiOn F (Ioi 0))
    (hr : 0 < r) (hs : 0 < s) (hroot : F r = 1) :
    (r < s ↔ F s < 1) ∧ (s < r ↔ 1 < F s) := by
  have hr' : r ∈ Ioi (0 : ℝ) := hr
  have hs' : s ∈ Ioi (0 : ℝ) := hs
  rw [← hroot]
  exact ⟨⟨hF hr' hs', fun h => by
      by_contra! hn
      exact (not_le_of_gt h) (hF.antitoneOn hs' hr' hn)⟩,
    ⟨hF hs' hr', fun h => by
      by_contra! hn
      exact (not_le_of_gt h) (hF.antitoneOn hr' hs' hn)⟩⟩

/-- The concave-transform form of the Jensen comparison at fixed growth.
This version gives a weak comparison and also covers a point-mass speed law.

Derived here using integral Jensen on a closed convex speed interval.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, proof of Theorem 4. -/
theorem mean_compare_of_concave (h : Hazard) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (growth lo hi : ℝ) (hν : ∀ᵐ v ∂ν, v ∈ Icc lo hi) (hid : Integrable id ν)
    (hc : ConcaveOn ℝ (Icc lo hi) (ageTransform h growth))
    (hcont : ContinuousOn (ageTransform h growth) (Icc lo hi))
    (hint : Integrable (ageTransform h growth) ν) :
    (∫ v, ageTransform h growth v ∂ν) ≤ ageTransform h growth (meanSpeed ν) :=
  hc.le_map_integral hcont isClosed_Icc hν hid hint

/-- Strict Jensen applies to a truly variable newborn speed law. An almost
surely constant speed is the only alternative to strict inequality here.

Derived here from Mathlib's strict Jensen theorem for probability measures.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, proof of Theorem 4. -/
theorem mean_compare_of_strictConcave (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (lo hi : ℝ) (hν : ∀ᵐ v ∂ν, v ∈ Icc lo hi) (hid : Integrable id ν)
    (hc : StrictConcaveOn ℝ (Icc lo hi) f) (hcont : ContinuousOn f (Icc lo hi))
    (hint : Integrable f ν) (hvar : ¬ ∀ᵐ v ∂ν, v = meanSpeed ν) :
    (∫ v, f v ∂ν) < f (meanSpeed ν) := by
  have h := hc.ae_eq_const_or_lt_map_average hcont isClosed_Icc hν hid hint
  simp only [average_eq_integral] at h
  exact h.resolve_left hvar

/-- The first derivative of the one-cell discount with respect to speed.

Derived here by differentiating the physical-time discount, away from speed zero.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, proof of Theorem 4 and Proposition 8. -/
theorem discountAt_speed_derivative (growth age v : ℝ) (hv : v ≠ 0) :
    HasDerivAt (discountAt growth age)
      ((growth * age / v ^ 2) * discountAt growth age v) v := by
  have hi := (hasDerivAt_id' v).inv hv
  have he := (hi.const_mul (-(growth * age))).exp
  convert he using 1
  · funext u
    simp [discountAt, div_eq_mul_inv]
  · simp only [discountAt, Pi.inv_apply, div_eq_mul_inv]
    ring_nf

/-- The second speed derivative retains the factor `1/v²` multiplying
`(λa/v)(λa/v−2)`. For `λa/v < 2` at positive inputs it is negative.

Derived here by differentiating the actual first derivative; this identity
precedes the integration by parts used for the population transform.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, proof of Theorem 4 and Proposition 9. -/
theorem discountAt_speed_second (growth age v : ℝ) (hv : v ≠ 0) :
    HasDerivAt (fun u => (growth * age / u ^ 2) * discountAt growth age u)
      ((growth * age / v) * (growth * age / v - 2) * discountAt growth age v / v ^ 2) v := by
  have hh := (hasDerivAt_const v (growth * age)).fun_div (hasDerivAt_pow 2 v) (pow_ne_zero 2 hv)
  have hm := hh.fun_mul (discountAt_speed_derivative growth age v hv)
  convert hm using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
  field_simp
  ring

/-- If a finite age bound and the entire speed interval enforce `λa/v < 2`,
the discount of each positive division age is strictly concave in speed.

Derived here from the one-cell second derivative. This is the mechanism of
the finite-age counterexample to the increasing-density comparison.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, curvature calculation in Theorem 4. -/
theorem discountAt_strictConcave (growth age lo hi : ℝ)
    (hg : 0 < growth) (ha : 0 < age) (hl : 0 < lo) (hs : growth * age < 2 * lo) :
    StrictConcaveOn ℝ (Icc lo hi) (discountAt growth age) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc lo hi)
  · intro v hv
    exact (discountAt_speed_derivative growth age v
      (hl.trans_le hv.1).ne').continuousAt.continuousWithinAt
  · intro v hv
    have hmem : v ∈ Icc lo hi := interior_subset hv
    have hvp := hl.trans_le hmem.1
    have heq : deriv (discountAt growth age) =ᶠ[𝓝 v]
        fun u => (growth * age / u ^ 2) * discountAt growth age u := by
      filter_upwards [Ioi_mem_nhds hvp] with u hu
      exact (discountAt_speed_derivative growth age u (show 0 < u from hu).ne').deriv
    change deriv (deriv (discountAt growth age)) v < 0
    rw [Filter.EventuallyEq.deriv_eq heq, (discountAt_speed_second growth age v hvp.ne').deriv]
    have hp : 0 < growth * age / v := div_pos (mul_pos hg ha) hvp
    have hn : growth * age / v - 2 < 0 := sub_neg.mpr ((div_lt_iff₀ hvp).2 (by linarith [hmem.1]))
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hn)
      (Real.exp_pos _)) (sq_pos_of_ne_zero hvp.ne')

/-- If finite ages and positive speeds keep every one-cell discount below its
inflection threshold, strict Jensen decreases the averaged discount at each
positive age. This criterion works even for increasing division-age densities.

Derived here from the explicitly computed second speed derivative.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, curvature calculation in Theorem 4. -/
theorem mean_discountAt_lt (ν : Measure ℝ) [IsProbabilityMeasure ν] (growth age lo hi : ℝ)
    (hg : 0 < growth) (ha : 0 < age) (hl : 0 < lo) (hs : growth * age < 2 * lo)
    (hν : ∀ᵐ v ∂ν, v ∈ Icc lo hi) (hid : Integrable id ν)
    (hvar : ¬ ∀ᵐ v ∂ν, v = meanSpeed ν) :
    (∫ v, discountAt growth age v ∂ν) < discountAt growth age (meanSpeed ν) := by
  have hmeas : Measurable (discountAt growth age) := by
    unfold discountAt
    exact (measurable_const.div measurable_id).neg.exp
  have hint : Integrable (discountAt growth age) ν := by
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hν] with v hv
    rw [discountAt, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (mul_nonneg hg.le ha.le) (hl.trans_le hv.1).le))
  refine mean_compare_of_strictConcave ν _ lo hi hν hid
    (discountAt_strictConcave growth age lo hi hg ha hl hs) ?_ hint hvar
  intro v hv
  exact (discountAt_speed_derivative growth age v
    (hl.trans_le hv.1).ne').continuousAt.continuousWithinAt

/-- A constant speed reduces the two-daughter characteristic to the single-speed
age integral. The Dirac law in this comparison is not a Lebesgue density.

Derived here by integrating the speed coordinate of the product law.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (10). -/
theorem characteristic_dirac (h : Hazard) [IsProbabilityMeasure (divisionLaw h)]
    (growth v : ℝ) (hg : 0 ≤ growth) (hv : 0 < v) (ha : ∀ᵐ a ∂(divisionLaw h), 0 ≤ a) :
    characteristic h (Measure.dirac v) growth = 2 * ageTransform h growth v := by
  have hd : ∀ᵐ w ∂(Measure.dirac v), 0 < w := by simpa using hv
  rw [characteristic_eq_integral _ _ _ (integrable_discountAt_prod _ _ growth hg ha hd),
    integral_dirac]

/-- Below the one-cell inflection threshold on a bounded age support, variability
reduces the characteristic at the reference speed. This comparison is independent
of whether the division-age density increases or decreases.

Derived here by integrating the strict Jensen comparison at each positive age.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, Eq. (11) and proof of Theorem 4. -/
theorem finiteAge_characteristic_lt (h : Hazard) [IsProbabilityMeasure (divisionLaw h)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (growth L lo hi : ℝ)
    (hg : 0 < growth) (hl : 0 < lo) (hs : growth * L ≤ 2 * lo)
    (ha : ∀ᵐ a ∂(divisionLaw h), a ∈ Ioo 0 L) (hν : ∀ᵐ v ∂ν, v ∈ Icc lo hi)
    (hid : Integrable id ν) (hvar : ¬ ∀ᵐ v ∂ν, v = meanSpeed ν) :
    characteristic h ν growth < characteristic h (Measure.dirac (meanSpeed ν)) growth := by
  have ha' := ha.mono fun _ hx => hx.1.le
  have hpos := hν.mono fun _ hv => hl.trans_le hv.1
  have hm : 0 < meanSpeed ν := by
    have h := integral_mono_ae (integrable_const lo) hid (hν.mono fun _ hv => hv.1)
    simpa [meanSpeed] using hl.trans_le (show lo ≤ ∫ v, id v ∂ν by simpa using h)
  have triple := integrable_discountAt_prod (divisionLaw h) ν growth hg.le ha' hpos
  have hdir : ∀ᵐ v ∂(Measure.dirac (meanSpeed ν)), 0 < v := by simpa using hm
  have href := integrable_discountAt_prod (divisionLaw h) (Measure.dirac (meanSpeed ν))
    growth hg.le ha' hdir
  have hright : Integrable (fun a => discountAt growth a (meanSpeed ν)) (divisionLaw h) := by
    simpa only [integral_dirac] using href.integral_prod_left
  have hlt : ∀ᵐ a ∂(divisionLaw h),
      (∫ v, discountAt growth a v ∂ν) < discountAt growth a (meanSpeed ν) := by
    filter_upwards [ha] with a hx
    exact mean_discountAt_lt ν growth a lo hi hg hx.1 hl
      ((mul_lt_mul_of_pos_left hx.2 hg).trans_le hs) hν hid hvar
  unfold characteristic mgf divisionTimeLaw
  have mapInt (μ : Measure ℝ) :
      (∫ t, Real.exp (-growth * id t) ∂(Measure.map (fun z : ℝ × ℝ => z.1 / z.2)
        ((divisionLaw h).prod μ))) =
        ∫ z : ℝ × ℝ, discountAt growth z.1 z.2 ∂((divisionLaw h).prod μ) := by
    have hm : Measurable (fun z : ℝ × ℝ => z.1 / z.2) := measurable_fst.div measurable_snd
    have he : Continuous (fun t : ℝ => Real.exp (-growth * id t)) := by fun_prop
    rw [integral_map hm.aemeasurable he.aestronglyMeasurable]
    congr 1
    funext z
    simp [discountAt, neg_mul, mul_div_assoc]
  rw [mapInt, mapInt, integral_prod _ triple, integral_prod _ href]
  simp only [integral_dirac]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  refine (integral_mono_ae triple.integral_prod_left hright (hlt.mono fun _ h => h.le)).lt_of_ne ?_
  intro he
  have he' := (integral_eq_iff_of_ae_le triple.integral_prod_left hright
    (hlt.mono fun _ h => h.le)).mp he
  exact ((he'.and hlt).exists).elim fun _ hh => (ne_of_lt hh.2) hh.1

/-- The integrated second speed derivative on a finite age interval retains a
right boundary term. Here `ψ L` is the left-continuous extension of the active
age density, not the value of its zero extension at the cutoff.

Derived here by differentiating `a² exp(−λ a/v)` in age and integrating by
parts. The theorem concerns the integrated curvature, not an unproved
interchange of differentiation and integration.

Source: Olivier, <https://arxiv.org/abs/1602.06970v2>, proof of Theorem 4, corrected. -/
theorem finiteAge_curvature (ψ ψ' : ℝ → ℝ) (growth v L : ℝ) (hv : v ≠ 0)
    (hc : ContinuousOn ψ (uIcc 0 L))
    (hd : ∀ a ∈ Ioo (min 0 L) (max 0 L), HasDerivAt ψ (ψ' a) a)
    (hi : IntervalIntegrable ψ' volume 0 L) :
    (∫ a in (0 : ℝ)..L, (growth * a / v) * (growth * a / v - 2) *
      discountAt growth a v / v ^ 2 * ψ a) =
    (growth / v ^ 3) * ((∫ a in (0 : ℝ)..L, a ^ 2 * discountAt growth a v * ψ' a) -
      L ^ 2 * discountAt growth L v * ψ L) := by
  let k := fun a : ℝ => a ^ 2 * discountAt growth a v
  let k' := fun a : ℝ => (2 * a - (growth / v) * a ^ 2) * discountAt growth a v
  have he (a : ℝ) : discountAt growth a v = Real.exp (-(growth / v) * a) := by
    unfold discountAt
    congr 1
    ring
  have hder (a : ℝ) : HasDerivAt k (k' a) a := by
    have h := (hasDerivAt_pow 2 a).fun_mul (((hasDerivAt_id' a).const_mul (-(growth / v))).exp)
    have hfun : k = (fun x => x ^ 2 * Real.exp (-(growth / v) * x)) := by
      funext x
      simp [k, he]
    rw [hfun]
    convert h using 1
    simp [k', he]
    ring
  have hcK : Continuous k := continuous_iff_continuousAt.mpr fun a => (hder a).continuousAt
  have hcK' : Continuous k' := by
    unfold k'
    simp_rw [he]
    fun_prop
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hc hcK.continuousOn hd (fun a _ => hder a) hi (hcK'.intervalIntegrable 0 L)
  have eqIntegrand (a : ℝ) : (growth * a / v) * (growth * a / v - 2) *
      discountAt growth a v / v ^ 2 * ψ a = -(growth / v ^ 3) * (ψ a * k' a) := by
    unfold k'
    field_simp [hv]
    ring
  simp_rw [eqIntegrand, intervalIntegral.integral_const_mul, hb]
  simp only [k, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, sub_zero]
  rw [show (∫ a in (0 : ℝ)..L, ψ' a * (a ^ 2 * discountAt growth a v)) =
      ∫ a in (0 : ℝ)..L, a ^ 2 * discountAt growth a v * ψ' a by
    simp_rw [mul_comm (ψ' _)]]
  ring

end Domains.Biology.Demography.AgingRateVariability
