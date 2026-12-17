/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attenuation of forward and backward contact tracing

The two convolution integrals in the first-order correction share a single Laplace
factor. Integrating over infection age first gives that factor even for delay laws
with atoms. We evaluate it for fixed and exponential delays and compare coefficients,
not the reproduction numbers at positive tracing probability.

These calculations use the kernels in `reproductionNumber_firstOrder_delay`. The
contact-tracing roadmap attributes the two special cases to Müller and Koopmann.
The branching-process expansion is a separate question.
-/

@[expose] public section

namespace WantedExt.Biology.TracingDelayWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- Infectious survival without tracing. -/
noncomputable def untracedSurvival (γ a : ℝ) : ℝ := Real.exp (-γ * a)

/-- The causal convolution `((1 - κ̂) * φ)(a) = ∫_{[0, a]} (1 - κ̂ (a - t)) dμ(t)`, where
`κ̂ = untracedSurvival γ` and the delay law `μ` takes the place of the delay density `φ`, so that
point masses are included. -/
noncomputable def forwardKernel (μ : Measure ℝ) (γ a : ℝ) : ℝ :=
  ∫ t in Icc 0 a, 1 - untracedSurvival γ (a - t) ∂μ

/-- The causal convolution `(1 * φ * (1 - κ̂))(a) = ∫_{[0, a]} forwardKernel μ γ b db`, where
`κ̂ = untracedSurvival γ` and the delay law `μ` takes the place of the delay density `φ`. -/
noncomputable def backwardKernel (μ : Measure ℝ) (γ a : ℝ) : ℝ :=
  ∫ b in Icc 0 a, forwardKernel μ γ b

/-- The backward-tracing contribution before the factor `p * pObs`. -/
noncomputable def backwardContribution (μ : Measure ℝ) (β γ : ℝ) : ℝ :=
  ∫ a in Ioi 0, β ^ 2 * untracedSurvival γ a * backwardKernel μ γ a

/-- The forward-tracing contribution before the factor `p * pObs`. -/
noncomputable def forwardContribution (μ : Measure ℝ) (β γ : ℝ) : ℝ :=
  ∫ a in Ioi 0, β * untracedSurvival γ a * forwardKernel μ γ a

/-- First-order decrease coefficient for attenuation `d` and reproduction
number `R₀`. -/
noncomputable def reductionCoefficient (pObs R₀ d : ℝ) : ℝ :=
  (1 / 2) * pObs * d * R₀ * (R₀ + 1)

-- On the triangle 0 ≤ t ≤ a, first integrate in a. A finite integral of the
-- nonnegative tails gives absolute integrability as well as the swap.
private theorem triangle (μ : Measure ℝ) [SFinite μ] (g : ℝ → ℝ → ℝ) (H : ℝ → ℝ)
    (hm : Measurable (Function.uncurry g)) (hp : ∀ a t, t ≤ a → 0 ≤ g a t)
    (ht : ∀ t, IntegrableOn (fun a => g a t) (Ici t) ∧ (∫ a in Ici t, g a t) = H t)
    (hh : IntegrableOn H (Ici 0) μ) :
    IntegrableOn (fun a => ∫ t in Icc 0 a, g a t ∂μ) (Ici 0) ∧
      (∫ a in Ici 0, ∫ t in Icc 0 a, g a t ∂μ) = ∫ t in Ici 0, H t ∂μ := by
  let F (a t : ℝ) := (Ici t).indicator (fun x => g x t) a
  have hmF : Measurable (Function.uncurry F) := by
    convert hm.indicator (measurableSet_le measurable_snd measurable_fst) using 1
    ext ⟨a, t⟩
    simp [F, Function.uncurry, indicator]
  have row (a : ℝ) : (∫ t in Ici 0, F a t ∂μ) = ∫ t in Icc 0 a, g a t ∂μ := by
    have he : F a = (Iic a).indicator (g a) := by
      ext t
      simp [F, indicator]
    rw [he, setIntegral_indicator measurableSet_Iic, Ici_inter_Iic]
  have col (t : ℝ) (ht0 : 0 ≤ t) : IntegrableOn (fun a => F a t) (Ici 0) ∧
      (∫ a in Ici 0, F a t) = H t := by
    have hs : Ici t ⊆ Ici 0 := Ici_subset_Ici.mpr ht0
    constructor
    · apply (integrable_indicator_iff measurableSet_Ici).mpr
      rw [IntegrableOn, Measure.restrict_restrict_of_subset hs]
      exact (ht t).1
    · unfold F
      rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr hs]
      exact (ht t).2
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ici 0)).prod (μ.restrict (Ici 0))) := by
    apply (integrable_prod_iff' hmF.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht0 using (col t ht0).1
    · refine Integrable.congr hh ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht0
      refine (col t ht0).2.symm.trans (integral_congr_ae ?_)
      filter_upwards with a
      have hF : 0 ≤ F a t := by
        by_cases h : t ≤ a
        · simpa [F, h] using hp a t h
        · simp [F, h]
      exact (Real.norm_of_nonneg hF).symm
  constructor
  · exact hi.integral_prod_left.congr (Eventually.of_forall row)
  · simp_rw [← row]
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht0 using (col t ht0).2

private theorem tail_exp {γ : ℝ} (hg : 0 < γ) (t : ℝ) :
    IntegrableOn (untracedSurvival γ) (Ici t) ∧
    (∫ a in Ici t, untracedSurvival γ a) = untracedSurvival γ t / γ := by
  constructor
  · exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hg) t)
  · unfold untracedSurvival
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hg), neg_div_neg_eq]

private theorem tail_forward {γ : ℝ} (hg : 0 < γ) (t : ℝ) :
    IntegrableOn (fun a => untracedSurvival γ a * (1 - untracedSurvival γ (a - t))) (Ici t) ∧
    (∫ a in Ici t, untracedSurvival γ a * (1 - untracedSurvival γ (a - t))) =
      untracedSurvival γ t / (2 * γ) := by
  have h (a : ℝ) : untracedSurvival γ a * (1 - untracedSurvival γ (a - t)) =
      untracedSurvival γ a - Real.exp (γ * t) * untracedSurvival (2 * γ) a := by
    unfold untracedSurvival
    rw [mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have h₂ := tail_exp (show 0 < 2 * γ by positivity) t
  have hi := Integrable.const_mul h₂.1 (Real.exp (γ * t))
  simp_rw [h]
  refine ⟨Integrable.sub (tail_exp hg t).1 hi, ?_⟩
  rw [integral_sub (tail_exp hg t).1 hi, integral_const_mul, (tail_exp hg t).2, h₂.2,
    ← mul_div_assoc, untracedSurvival, untracedSurvival, ← Real.exp_add]
  ring_nf

private theorem gap_nonneg {γ a t : ℝ} (hg : 0 < γ) (ht : t ≤ a) :
    0 ≤ 1 - untracedSurvival γ (a - t) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hg.le) (sub_nonneg.mpr ht)))

private theorem forward_age (μ : Measure ℝ) [IsFiniteMeasure μ] {γ : ℝ} (hg : 0 < γ) :
    IntegrableOn (fun a => untracedSurvival γ a * forwardKernel μ γ a) (Ici 0) ∧
    (∫ a in Ici 0, untracedSurvival γ a * forwardKernel μ γ a) =
      (∫ t in Ici 0, untracedSurvival γ t ∂μ) / (2 * γ) := by
  have hi : IntegrableOn (untracedSurvival γ) (Ici 0) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · unfold untracedSurvival
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [untracedSurvival, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) ht)
  have he := triangle μ (fun a t => untracedSurvival γ a * (1 - untracedSurvival γ (a - t)))
    (fun t => untracedSurvival γ t / (2 * γ))
    (by unfold Function.uncurry untracedSurvival; fun_prop)
    (fun _ _ ht => mul_nonneg (Real.exp_pos _).le (gap_nonneg hg ht))
    (tail_forward hg) (Integrable.div_const hi _)
  simp only [integral_const_mul, integral_div] at he
  exact he

private theorem backward_age (μ : Measure ℝ) [IsFiniteMeasure μ] {γ : ℝ} (hg : 0 < γ) :
    (∫ a in Ici 0, untracedSurvival γ a * backwardKernel μ γ a) =
      (∫ t in Ici 0, untracedSurvival γ t ∂μ) / (2 * γ) / γ := by
  have hm : Measurable (forwardKernel μ γ) := by
    let f (a t : ℝ) := (Icc 0 a).indicator (fun x => 1 - untracedSurvival γ (a - x)) t
    have hf : Measurable (Function.uncurry f) := by
      have h : Measurable (fun x : ℝ × ℝ => 1 - untracedSurvival γ (x.1 - x.2)) := by
        unfold untracedSurvival
        fun_prop
      have hs : MeasurableSet {x : ℝ × ℝ | 0 ≤ x.2} :=
        measurableSet_le measurable_const measurable_snd
      convert h.indicator (hs.inter (measurableSet_le measurable_snd measurable_fst)) using 1
      ext ⟨a, t⟩
      simp [Function.uncurry, f, indicator]
    have h := hf.stronglyMeasurable.integral_prod_right (ν := μ)
    simp only [f, integral_indicator measurableSet_Icc] at h
    exact h.measurable
  have hi := forward_age μ hg
  have he := triangle volume (fun a t => untracedSurvival γ a * forwardKernel μ γ t)
    (fun t => untracedSurvival γ t * forwardKernel μ γ t / γ)
    (by unfold Function.uncurry untracedSurvival; fun_prop)
    (fun _ _ _ => mul_nonneg (Real.exp_pos _).le
      (setIntegral_nonneg measurableSet_Icc fun _ ht => gap_nonneg hg ht.2))
    (fun t => by
      refine ⟨Integrable.mul_const (tail_exp hg t).1 _, ?_⟩
      rw [integral_mul_const, (tail_exp hg t).2, div_mul_eq_mul_div])
    (Integrable.div_const hi.1 _)
  simp only [integral_const_mul, integral_div, hi.2] at he
  exact he.2

/-- For positive recovery rate `γ` and any finite delay measure, let `L` be the
integral of untraced survival over nonnegative delays. The forward and backward
terms in the Müller–Koopmann model are `R₀ L / 2` and `R₀² L / 2`, where `R₀ = β / γ`. -/
theorem tracing_integrals (μ : Measure ℝ) [IsFiniteMeasure μ] (β : ℝ) {γ : ℝ} (hg : 0 < γ) :
    forwardContribution μ β γ = β / γ / 2 * (∫ t in Ici 0, untracedSurvival γ t ∂μ) ∧
    backwardContribution μ β γ = (β / γ) ^ 2 / 2 * (∫ t in Ici 0, untracedSurvival γ t ∂μ) := by
  unfold forwardContribution backwardContribution
  simp only [mul_assoc, ← integral_Ici_eq_integral_Ioi, integral_const_mul,
    (forward_age μ hg).2, backward_age μ hg]
  constructor <;> ring

private theorem exp_transform {r γ : ℝ} (hr : 0 < r) (hg : 0 < γ) :
    (∫ t in Ici 0, untracedSurvival γ t ∂expMeasure r) = r / (r + γ) := by
  have hd : Measurable (gammaPDF 1 r) := by
    unfold gammaPDF gammaPDFReal
    apply Measurable.ennreal_ofReal
    apply Measurable.ite measurableSet_Ici
    · simp only [sub_self, Real.rpow_zero, mul_one]
      fun_prop
    · exact measurable_const
  calc
    _ = ∫ t in Ici 0, r * untracedSurvival (r + γ) t := by
      rw [expMeasure, gammaMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul hd
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ici]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [smul_eq_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr t)]
      simp only [gammaPDFReal, ite_eq_left (mem_Ici.mp ht), Real.rpow_one, Real.Gamma_one,
        div_one, sub_self, Real.rpow_zero, mul_one, untracedSurvival, mul_assoc, ← Real.exp_add]
      ring_nf
    _ = r / (r + γ) := by
      rw [integral_const_mul, (tail_exp (add_pos hr hg) 0).2, untracedSurvival, mul_zero,
        Real.exp_zero, ← mul_div_assoc, mul_one]

/-- At positive recovery rate `γ` and mean delay `T > 0`, the Müller–Koopmann
contributions sum, after multiplication by `pObs`, to the reduction coefficient
with factor `exp (-γ T)` for fixed delay and `1 / (1 + T γ)` for exponential delay. -/
theorem tracing_delay_factors (β pObs : ℝ) {γ T : ℝ} (hg : 0 < γ) (hT : 0 < T) :
    pObs * (backwardContribution (Measure.dirac T) β γ +
        forwardContribution (Measure.dirac T) β γ) =
      reductionCoefficient pObs (β / γ) (Real.exp (-γ * T)) ∧
    pObs * (backwardContribution (expMeasure (1 / T)) β γ +
        forwardContribution (expMeasure (1 / T)) β γ) =
      reductionCoefficient pObs (β / γ) (1 / (1 + T * γ)) := by
  have hr := one_div_pos.mpr hT
  let := isProbabilityMeasure_expMeasure hr
  have hd := tracing_integrals (Measure.dirac T) β hg
  have he := tracing_integrals (expMeasure (1 / T)) β hg
  have h : 1 / T / (1 / T + γ) = 1 / (1 + T * γ) := by
    field_simp
  unfold reductionCoefficient
  constructor
  · rw [hd.1, hd.2, setIntegral_dirac, ite_eq_left (mem_Ici.mpr hT.le), untracedSurvival]
    ring
  · rw [he.1, he.2, exp_transform hr hg, h]
    ring

/-- For positive contact and recovery rates, measure the mean delay `T > 0` in
infectious periods, `x = T γ`. The exponential-delay factor `1 / (1 + x)` strictly
exceeds the fixed-delay factor `exp (-x)`, as does the Müller–Koopmann reduction
coefficient when `pObs > 0`. Multiplying the factors by `x` gives limits `1` and `0`,
respectively, at infinity. -/
theorem delay_attenuation {β γ : ℝ} (hb : 0 < β) (hg : 0 < γ) (pObs : ℝ) :
    (∀ (T : ℝ), 0 < T →
      T / (1 / γ) = T * γ ∧
      Real.exp (-γ * T) < 1 / (1 + T * γ) ∧
      (0 < pObs →
        reductionCoefficient pObs (β / γ) (Real.exp (-γ * T)) <
          reductionCoefficient pObs (β / γ) (1 / (1 + T * γ)))) ∧
    Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => x * (1 / (1 + x))) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    have ht := mul_pos hT hg
    have hh : Real.exp (-γ * T) < 1 / (1 + T * γ) := by
      rw [neg_mul, mul_comm γ T, Real.exp_neg, ← one_div, add_comm]
      exact one_div_lt_one_div_of_lt (by positivity) (Real.add_one_lt_exp ht.ne')
    refine ⟨by rw [one_div, div_inv_eq_mul], hh, fun hp => ?_⟩
    unfold reductionCoefficient
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hh (by positivity)) (by positivity)) (by positivity)
  · simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  · have hi : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
    ring

end WantedExt.Biology.TracingDelayWanted
