/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Survival of old cohorts in a single age-structured patch

The time-independent logistic model has no dispersal and unit regulation. The example has
fertility and mortality both equal to twice the initial density, an exponential of rate one.
Age is unbounded. In particular, this is not a counterexample to the finite-lifespan theorem.

Sources: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren,
*Persistence analysis of the age-structured population model on several patches*,
arXiv:1608.04492v1, §§2–3, equations (1)–(7); the example is derived here.
For the finite-lifespan conditions see the same authors, *Global stability of an age-structured
population model on several temporally variable patches*, doi:10.1007/s00285-021-01701-3, §2.1.
-/

@[expose] public section

noncomputable section

namespace AgeStructuredPatch

open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction NNReal

/-- Linear survival from age `s` to age `a` is `exp (2 (exp (-a) - exp (-s)))`.
Hypotheses: mortality at age `v` is `2 exp (-v)`; the biological range is `0 ≤ s ≤ a`.
Sources: arXiv:1608.04492v1, §3, scalar net reproductive rate; evaluated here. -/
def survival (s a : ℝ) : ℝ := exp (2 * (exp (-a) - exp (-s)))

/-- The density at age `a` of a cohort of density `z` at age `s` is
`z S / (1 + z (1 - S))`, where `S` is linear survival from `s` to `a`.
Hypotheses: unit regulation, no dispersal, mortality `2 exp (-a)`; biologically `z ≥ 0`, `s ≤ a`.
Sources: arXiv:1608.04492v1, §2, equation (1); scalar characteristic derived here. -/
def cohort (z s a : ℝ) : ℝ := z * survival s a / (1 + z * (1 - survival s a))

private lemma survival_le_one {s a : ℝ} (h : s ≤ a) : survival s a ≤ 1 := by
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg h))))

private lemma den_pos {z s a : ℝ} (hz : 0 ≤ z) (h : s ≤ a) :
    0 < 1 + z * (1 - survival s a) := by
  linarith [mul_nonneg hz (sub_nonneg.mpr (survival_le_one h))]

private lemma cohort_bounds {z s a : ℝ} (hz : 0 ≤ z) (h : s ≤ a) :
    0 ≤ cohort z s a ∧ cohort z s a ≤ z := by
  have hS := survival_le_one h
  have hpos : 0 < survival s a := exp_pos _
  have hd := den_pos hz h
  unfold cohort
  refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_⟩
  calc z * survival s a ≤ z * 1 := mul_le_mul_of_nonneg_left hS hz
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hz (sub_nonneg.mpr hS)]) hz

private lemma survival_deriv (s a : ℝ) : HasDerivAt (survival s)
    (-(2 * exp (-a)) * survival s a) a := by
  unfold survival
  convert (((((hasDerivAt_id a).neg.exp).sub_const (exp (-s))).const_mul 2).exp) using 1 <;>
    dsimp; ring

/-- The explicit cohort starts at density `z` and its age derivative is
`-2 exp (-a) n (1 + n)` for its current density `n`.
Hypotheses: `z ≥ 0`.
Hypotheses: `s ≤ a` for the initial and terminal ages.
Sources: arXiv:1608.04492v1, §2, equation (1), one patch; verification derived here. -/
theorem cohort_characteristic {z s a : ℝ} (hz : 0 ≤ z) (h : s ≤ a) :
    cohort z s s = z ∧ HasDerivAt (cohort z s)
      (-(2 * exp (-a)) * cohort z s a * (1 + cohort z s a)) a := by
  refine ⟨by simp [cohort, survival], ?_⟩
  have hs := survival_deriv s a
  have hd := (den_pos hz h).ne'
  unfold cohort
  convert (hs.const_mul z).div ((((hs.const_sub 1).const_mul z).const_add 1)) hd using 1
  field_simp
  ring

/-- The explicit survival is the exponential of the negative accumulated mortality.
Hypotheses: the integration limits `s` and `a` are real; the integral is oriented.
Sources: arXiv:1608.04492v1, §3, scalar net reproductive rate; evaluated here. -/
theorem survival_eq_integral (s a : ℝ) :
    survival s a = exp (-(∫ v in s..a, 2 * exp (-v))) := by
  have hi : (∫ v in s..a, 2 * exp (-v)) = -2 * exp (-a) - -2 * exp (-s) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -2 * exp (-v))
    · intro x _
      convert ((hasDerivAt_id x).neg.exp.const_mul (-2)) using 1 <;> dsimp; ring
    · exact (show Continuous (fun v : ℝ => 2 * exp (-v)) by fun_prop).intervalIntegrable _ _
  rw [hi]; unfold survival; congr 1; ring

/-- The birth integral against the initial density equals its value one at age zero.
Hypotheses: fertility `2 exp (-a)`, initial density `exp (-a)`, and all positive ages.
Sources: arXiv:1608.04492v1, §2, equations (2)–(3); compatibility evaluated here. -/
theorem initial_birth_integral : (∫ a : ℝ in Ioi 0, 2 * exp (-a) * exp (-a)) = 1 := by
  have he (a : ℝ) : 2 * exp (-a) * exp (-a) = 2 * exp ((-2) * a) := by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  simp_rw [he]; rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  norm_num

private lemma survival_limit : Tendsto (survival 0) atTop (𝓝 (exp (-2))) := by
  have ht : Tendsto (fun a : ℝ => exp (-a)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  change Tendsto (fun a : ℝ => exp (2 * (exp (-a) - exp (-0)))) atTop _
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
    ((ht.sub_const (exp (-0))).const_mul 2)

private lemma reproductive_integral :
    (∫ a : ℝ in Ioi 0, 2 * exp (-a) * survival 0 a) = 1 - exp (-2) := by
  have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) : HasDerivAt (fun a => -survival 0 a)
      (2 * exp (-x) * survival 0 x) x := by
    convert (survival_deriv 0 x).neg using 1
    ring
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun x _ => mul_nonneg (by positivity) (exp_pos _).le) survival_limit.neg
  rw [show (1 : ℝ) - exp (-2) = -exp (-2) + 1 by ring]
  simpa [survival] using hi

/-- The scalar net reproductive rate, defined using accumulated mortality, is `1 - exp (-2) < 1`.
Hypotheses: one patch, fertility and mortality `2 exp (-a)`, with no terminal age.
Sources: arXiv:1608.04492v1, §3, scalar net reproductive rate; evaluation derived here. -/
theorem reproduction_number :
    (∫ a : ℝ in Ioi 0, 2 * exp (-a) * exp (-(∫ v in (0 : ℝ)..a, 2 * exp (-v)))) =
      1 - exp (-2) ∧ 1 - exp (-2) < 1 := by
  simp_rw [← survival_eq_integral]
  exact ⟨reproductive_integral, by linarith [exp_pos (-2)]⟩

private lemma old_lower {s a : ℝ} (hs : 0 ≤ s) (ha : s ≤ a) :
    exp (-s) * (exp (-2) / 2) ≤ cohort (exp (-s)) s a := by
  have hz := (exp_pos (-s)).le
  have hz1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hS := survival_le_one ha
  have hS0 : 0 < survival s a := exp_pos _
  have hSe : exp (-2) ≤ survival s a := exp_le_exp.mpr (by linarith [exp_pos (-a)])
  have hd := den_pos hz ha
  have hD : 1 + exp (-s) * (1 - survival s a) ≤ 2 := by
    nlinarith [mul_nonneg hz hS0.le]
  apply (le_div_iff₀ hd).mpr
  calc exp (-s) * (exp (-2) / 2) * (1 + exp (-s) * (1 - survival s a)) ≤
        exp (-s) * (exp (-2) / 2) * 2 := mul_le_mul_of_nonneg_left hD (by positivity)
       _ = exp (-s) * exp (-2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hSe hz

/-- Integrating the individuals present initially over their initial ages leaves a time-uniform
positive lower bound on their surviving mass, without counting any later births.
Hypotheses: elapsed time `t ≥ 0` and initial density `exp (-s)` at starting age `s ≥ 0`.
Sources: arXiv:1608.04492v1, §§2–3, equation (1); infinite-lifespan estimate derived here. -/
theorem surviving_initial_mass {t : ℝ} (ht : 0 ≤ t) :
    0 < exp (-2) / 2 ∧ exp (-2) / 2 ≤ ∫ s : ℝ in Ioi 0, cohort (exp (-s)) s (s + t) := by
  have hmeas : Measurable (fun s : ℝ => cohort (exp (-s)) s (s + t)) := by
    unfold cohort survival; fun_prop
  have hint : IntegrableOn (fun s : ℝ => cohort (exp (-s)) s (s + t)) (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono' hmeas.aestronglyMeasurable
    filter_upwards with s
    have h := cohort_bounds (exp_pos (-s)).le (show s ≤ s + t by linarith)
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  refine ⟨by positivity, ?_⟩
  calc exp (-2) / 2 = ∫ s : ℝ in Ioi 0, exp (-s) * (exp (-2) / 2) := by
         rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
       _ ≤ _ := setIntegral_mono_on ((integrableOn_exp_neg_Ioi 0).mul_const _) hint
         measurableSet_Ioi fun s hs => old_lower (le_of_lt hs) (by linarith)

/-- The density at age `a` and time `t` is the characteristic from age zero for `a ≤ t`, and
otherwise is the characteristic from age `a - t` in the initial population.
Hypotheses: newborn trace `b`; its absolute value gives the nonnegative boundary input.
Hypotheses: the biological domain is `a,t ≥ 0`; the formula is extended to all real arguments.
Sources: arXiv:1608.04492v1, §§2–3, equations (1)–(6); explicit characteristics derived here. -/
def density (b : ℝ → ℝ) (a t : ℝ) : ℝ :=
  if a ≤ t then cohort |b (t - a)| 0 a else cohort (exp (-(a - t))) (a - t) a

private lemma density_meas (b : ℝ →ᵇ ℝ) (t : ℝ) : Measurable (density b · t) := by
  have hb := b.continuous.measurable
  unfold density cohort survival
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

private lemma density_bounds (b : ℝ →ᵇ ℝ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ density b a t ∧ density b a t ≤ max ‖b‖ 1 := by
  unfold density
  split_ifs with h
  · have H := cohort_bounds (abs_nonneg (b (t - a))) ha
    exact ⟨H.1, H.2.trans ((b.norm_coe_le_norm _).trans (le_max_left _ _))⟩
  · have H := cohort_bounds (exp_pos (-(a - t))).le (show a - t ≤ a by linarith)
    exact ⟨H.1, H.2.trans ((exp_le_one_iff.mpr (by linarith)).trans (le_max_right _ _))⟩

private lemma fertility_dom (b : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), ‖2 * exp (-a) * density b a t‖ ≤
      (2 * max ‖b‖ 1) * exp (-a) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
  have h := density_bounds b (le_of_lt ha) ht
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h.1)]
  calc _ ≤ 2 * exp (-a) * max ‖b‖ 1 := mul_le_mul_of_nonneg_left h.2 (by positivity)
       _ = _ := by ring

private lemma fertility_int (b : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun a => 2 * exp (-a) * density b a t) (Ioi 0) :=
  ((integrableOn_exp_neg_Ioi 0).const_mul (2 * max ‖b‖ 1)).mono'
    (((show Measurable (fun a : ℝ => 2 * exp (-a)) by fun_prop).mul
      (density_meas b t)).aestronglyMeasurable) (fertility_dom b ht)

private def renewalValue (b : ℝ →ᵇ ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), 2 * exp (-a) * density b a (max t 0)

private lemma renewal_cont (b : ℝ →ᵇ ℝ) : Continuous (renewalValue b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun a : ℝ => (2 * max ‖b‖ 1) * exp (-a))
  · exact .of_forall fun u => (fertility_int b (le_max_right u 0)).1
  · exact .of_forall fun u => fertility_dom b (le_max_right u 0)
  · exact (integrableOn_exp_neg_Ioi 0).const_mul _
  · have hne : ∀ᵐ a : ℝ ∂volume, a ≠ max t 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem (μ := volume) measurableSet_Ioi]
      with a ha hpos
    apply ContinuousAt.const_mul
    have hm : Continuous (fun x : ℝ => max x 0) := by fun_prop
    rcases lt_or_gt_of_ne ha with h | h
    · have he := hm.continuousAt.eventually (Ioi_mem_nhds h)
      refine ContinuousAt.congr_of_eventuallyEq (f := fun x =>
        cohort |b (max x 0 - a)| 0 a) ?_ ?_
      · unfold cohort survival
        fun_prop (disch := exact (den_pos (abs_nonneg _) (le_of_lt hpos)).ne')
      · filter_upwards [he] with x hx using ite_eq_left (le_of_lt hx)
    · have he := hm.continuousAt.eventually (Iio_mem_nhds h)
      refine ContinuousAt.congr_of_eventuallyEq (f := fun x =>
        cohort (exp (-(a - max x 0))) (a - max x 0) a) ?_ ?_
      · unfold cohort survival
        fun_prop (disch := exact (den_pos (exp_pos _).le (sub_le_self _ (le_max_right t 0))).ne')
      · filter_upwards [he] with x hx using ite_eq_right (not_le.mpr hx)

private def renewal (b : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (renewalValue b) (renewal_cont b)
    (2 * max ‖b‖ 1) fun t => by
      have h := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul _)
        (fertility_dom b (le_max_right t 0))
      simpa only [renewalValue, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] using h

private lemma cohort_dist {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    |cohort x 0 a - cohort y 0 a| ≤ survival 0 a * |x - y| := by
  have hs := survival_le_one ha
  have hs0 : 0 < survival 0 a := exp_pos _
  have hx1 : 1 ≤ 1 + x * (1 - survival 0 a) := by linarith [mul_nonneg hx (sub_nonneg.mpr hs)]
  have hy1 : 1 ≤ 1 + y * (1 - survival 0 a) := by linarith [mul_nonneg hy (sub_nonneg.mpr hs)]
  have hD := one_le_mul_of_one_le_of_one_le hx1 hy1
  have hid : cohort x 0 a - cohort y 0 a = survival 0 a * (x - y) /
      ((1 + x * (1 - survival 0 a)) * (1 + y * (1 - survival 0 a))) := by
    unfold cohort; field_simp [(den_pos hx ha).ne', (den_pos hy ha).ne']; ring
  rw [hid, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (lt_of_lt_of_le zero_lt_one hD)]
  exact div_le_self (mul_nonneg hs0.le (abs_nonneg _)) hD

private lemma density_dist (b c : ℝ →ᵇ ℝ) {a t : ℝ} (ha : 0 ≤ a) :
    |density b a t - density c a t| ≤ survival 0 a * dist b c := by
  unfold density
  split_ifs with h
  · apply (cohort_dist (abs_nonneg _) (abs_nonneg _) ha).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (abs_norm_sub_norm_le (b (t-a)) (c (t-a))).trans
      (BoundedContinuousFunction.dist_coe_le_dist (f := b) (g := c) _)
  · simp only [sub_self, abs_zero]; exact mul_nonneg (exp_pos _).le dist_nonneg

private lemma reproductive_int : IntegrableOn (fun a : ℝ => 2 * exp (-a) * survival 0 a)
    (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul 2).mono'
  · unfold survival; fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
    have hs : 0 < survival 0 a := exp_pos _
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (survival_le_one (le_of_lt ha))

private lemma renewal_fixed : ∃ b : ℝ →ᵇ ℝ, renewal b = b := by
  let k : ℝ≥0 := ⟨1 - exp (-2), sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))⟩
  have hc : ContractingWith k renewal := by
    refine ⟨show (1 - exp (-2) : ℝ) < 1 from reproduction_number.2,
      LipschitzWith.of_dist_le_mul fun b c => (BoundedContinuousFunction.dist_le
        (mul_nonneg k.coe_nonneg dist_nonneg)).mpr fun t => ?_⟩
    change |renewalValue b t - renewalValue c t| ≤ (1 - exp (-2)) * dist b c
    unfold renewalValue
    rw [← integral_sub (fertility_int b (le_max_right t 0)) (fertility_int c (le_max_right t 0))]
    have h := norm_integral_le_of_norm_le (reproductive_int.mul_const (dist b c)) (f := fun a =>
      2 * exp (-a) * density b a (max t 0) - 2 * exp (-a) * density c a (max t 0)) (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * exp (-a))]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left
          (density_dist b c (t := max t 0) (le_of_lt ha)) (by positivity : 0 ≤ 2 * exp (-a)))
    simpa [Real.norm_eq_abs, integral_mul_const, reproductive_integral] using h
  exact ⟨hc.fixedPoint renewal, hc.fixedPoint_isFixedPt⟩

private lemma total_int (b : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (density b · t) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (max ‖b‖ 1 * exp t)).mono'
    (density_meas b t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
  rw [Real.norm_of_nonneg (density_bounds b (le_of_lt ha) ht).1, mul_assoc, ← exp_add]
  by_cases hat : a ≤ t
  · exact (density_bounds b (le_of_lt ha) ht).2.trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by linarith)))
  · rw [density, ite_eq_right hat, show t + -a = -(a - t) by ring]
    exact (cohort_bounds (exp_pos _).le (sub_le_self _ ht)).2.trans
      (le_mul_of_one_le_left (exp_pos _).le (le_max_right _ _))

private lemma total_lower (b : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    exp (-2) / 2 ≤ ∫ a in Ioi (0 : ℝ), density b a t := by
  have H := total_int b ht
  have htail := H.mono_set (Ioi_subset_Ioi ht)
  calc exp (-2) / 2 = ∫ a : ℝ in Ioi t, ((exp (-2) / 2) * exp t) * exp (-a) := by
         rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← exp_add]; simp
       _ ≤ ∫ a in Ioi t, density b a t := by
         apply setIntegral_mono_on ((integrableOn_exp_neg_Ioi t).const_mul _) htail
           measurableSet_Ioi
         intro a ha
         simp only [density, ite_eq_right (not_le.mpr ha), mul_assoc, ← exp_add]
         rw [show t + -a = -(a - t) by ring, mul_comm]
         exact old_lower (sub_nonneg.mpr (le_of_lt ha)) (sub_le_self _ ht)
       _ ≤ _ := setIntegral_mono_set H (by
         filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
         exact (density_bounds b (le_of_lt ha) ht).1)
           (Filter.Eventually.of_forall (Ioi_subset_Ioi ht))

/-- There is a bounded continuous newborn trace with the birth boundary at every time. Its
characteristic density starts with `exp (-a)` and has finite total mass at every time, always at
least `exp (-2) / 2 > 0`, despite the subcritical scalar net reproductive rate.
Hypotheses: one patch, zero dispersal, unit regulation, unbounded ages, both rates `2 exp (-a)`.
Sources: arXiv:1608.04492v1, §§2–3, equations (1)–(6); counterexample derived here. -/
theorem infinite_lifespan_counterexample :
    (∫ a : ℝ in Ioi 0, 2 * exp (-a) * exp (-a)) = exp (-(0 : ℝ)) ∧
    (∫ a : ℝ in Ioi 0, 2 * exp (-a) * exp (-(∫ v in (0 : ℝ)..a, 2 * exp (-v)))) =
      1 - exp (-2) ∧ 1 - exp (-2) < 1 ∧ 0 < exp (-2) / 2 ∧
    ∃ b : ℝ →ᵇ ℝ, (∀ a ≥ 0, density b a 0 = exp (-a)) ∧ ∀ t ≥ 0,
      density b 0 t = b t ∧ b t = (∫ a in Ioi 0, 2 * exp (-a) * density b a t) ∧
      IntegrableOn (density b · t) (Ioi 0) ∧ exp (-2) / 2 ≤ ∫ a in Ioi 0, density b a t := by
  obtain ⟨b, hb⟩ := renewal_fixed
  have heq (t : ℝ) (ht : 0 ≤ t) : b t = ∫ a in Ioi 0, 2 * exp (-a) * density b a t := by
    have he := congrArg (fun g : ℝ →ᵇ ℝ => g t) hb.symm
    change b t = ∫ a in Ioi 0, 2 * exp (-a) * density b a (max t 0) at he
    simpa only [max_eq_left ht] using he
  have hinit (a : ℝ) (ha : 0 < a) : density b a 0 = exp (-a) := by
    simp [density, not_le.mpr ha, cohort, survival]
  have hb0 : b 0 = 1 := by
    rw [heq 0 le_rfl, ← initial_birth_integral]
    exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by rw [hinit a ha]
  refine ⟨by simpa using initial_birth_integral, reproduction_number.1, reproduction_number.2,
    by positivity, b, ?_, fun t ht => ⟨?_, heq t ht, total_int b ht, total_lower b ht⟩⟩
  · intro a ha
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp [density, cohort, survival, hb0]
    · exact hinit _ ha
  · have hn : 0 ≤ b t := by
      rw [heq t ht]; apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
      exact mul_nonneg (by positivity) (density_bounds b (le_of_lt ha) ht).1
    simp [density, ht, cohort, survival, abs_of_nonneg hn]

/-- A compatible bounded continuous newborn trace gives a continuous nonnegative density on
the closed age-time quadrant, uniformly bounded by `max ‖b‖ 1` there. In particular, continuity
holds where the initial and newborn characteristics meet, not just on the two open regions.
Hypotheses: `b` is a bounded continuous real trace with `b 0 = 1`.
Sources: arXiv:1608.04492v1, §§2–3, (1)–(3); gluing the explicit characteristics is derived here. -/
theorem density_regular (b : ℝ →ᵇ ℝ) (hb : b 0 = 1) :
    ContinuousOn (fun p : ℝ × ℝ => density b p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      ∀ a ≥ 0, ∀ t ≥ 0, 0 ≤ density b a t ∧ density b a t ≤ max ‖b‖ 1 := by
  refine ⟨?_, fun _ ha _ ht => density_bounds b ha ht⟩
  let s (p : ℝ × ℝ) := max (p.1 - p.2) 0
  let z (p : ℝ × ℝ) := |b (max (p.2 - p.1) 0)| * exp (-(s p))
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hz : Continuous z := by dsimp [z]; fun_prop
  apply ContinuousOn.congr (f := fun p : ℝ × ℝ => cohort (z p) (s p) p.1)
  · unfold cohort survival
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    exact (den_pos (mul_nonneg (abs_nonneg _) (exp_pos _).le)
      (max_le (sub_le_self _ hp.2) hp.1)).ne'
  · rintro ⟨a,t⟩ h
    by_cases hat : a ≤ t
    · simp [density, hat, s, z, max_eq_left (sub_nonneg.mpr hat), max_eq_right (sub_nonpos.mpr hat)]
    · have hta := (lt_of_not_ge hat).le
      simp [density, hat, s, z, max_eq_left (sub_nonneg.mpr hta), max_eq_right (sub_nonpos.mpr hta),
        hb]

end AgeStructuredPatch
