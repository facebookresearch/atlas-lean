/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Diagnostics.BinaryObservation
public import MathlibExt.Probability.Causality.CausalIdentification
import MathlibExt.Probability.Causality.Standardization

/-!
# Misclassified binary exposure: attenuation of a mean difference

Nondifferential recording of a binary exposure scales the mean-difference coefficient by the
predictive-value factor `p + n - 1`. The main result,
`meanDifference_ratio_eq_ppv_add_npv_sub_one`,
says that for a measurable binary exposure `E`, its measurable binary recording `EStar`
and a measurable, integrable outcome `Y`, with positive mass on every value of `E` and
`EStar` and `EStar` conditionally independent of `Y` given `E`, the ratio of the recorded to
the true mean difference equals
`p + n - 1` when the true difference is nonzero, where `p` and `n` are the positive and
negative predictive values from Bayes' formula.

Source: R. H. Keogh, P. A. Shaw, P. Gustafson, R. J. Carroll, V. Deffner, K. W. Dodd,
H. Küchenhoff, J. A. Tooze, M. P. Wallace, V. Kipnis and L. S. Freedman, "STRATOS guidance
document on measurement error and misclassification of variables in observational
epidemiology: Part 1—Basic theory and simple methods of adjustment", Statistics in Medicine
39(16) (2020), 2197–2231, §3.2.1, equation (14), and §2.2, equation (4),
https://doi.org/10.1002/sim.8532.
-/

@[expose] public section

namespace Domains.Biology.MisclassifiedExposure

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality
open MathlibExt.Biology.Diagnostics.BinaryObservation

/-- The `false` fibre is the complement of the `true` fibre. -/
private theorem preimage_false_eq_compl {Ω : Type*} (X : Ω → Bool) :
    X ⁻¹' {false} = (X ⁻¹' {true})ᶜ := by
  ext ω
  cases h : X ω <;> simp [h]

/-- Conditional independence also factors the `false`-stratum integral, with weight `1 - q`. -/
private theorem setIntegral_false_stratum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E EStar : Ω → Bool) (Y : Ω → ℝ) (hEStar : Measurable EStar)
    (hY : Measurable Y) (hYi : Integrable Y μ)
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E) (e : Bool) :
    ∫ ω in EStar ⁻¹' {false} ∩ E ⁻¹' {e}, Y ω ∂μ =
      (1 - propensity μ (EStar ⁻¹' {true}) E e) * ∫ ω in E ⁻¹' {e}, Y ω ∂μ := by
  have hT : MeasurableSet (EStar ⁻¹' {true}) := hEStar (measurableSet_singleton true)
  have hsplit : ∫ ω in E ⁻¹' {e} ∩ EStar ⁻¹' {true}, Y ω ∂μ +
      ∫ ω in E ⁻¹' {e} \ EStar ⁻¹' {true}, Y ω ∂μ = ∫ ω in E ⁻¹' {e}, Y ω ∂μ :=
    integral_inter_add_sdiff hT hYi.integrableOn
  have htrue := setIntegral_inter_eq_propensity_mul hY hnd e
  have hsdiff : E ⁻¹' {e} \ EStar ⁻¹' {true} = EStar ⁻¹' {false} ∩ E ⁻¹' {e} := by
    rw [Set.sdiff_eq, ← preimage_false_eq_compl EStar, Set.inter_comm]
  rw [hsdiff, Set.inter_comm (E ⁻¹' {e}) (EStar ⁻¹' {true}), htrue] at hsplit
  linear_combination hsplit

/-- A stratum integral is the stratum mass times the conditional mean. -/
private theorem setIntegral_eq_mass_mul_condMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Ω → Bool) (Y : Ω → ℝ) (e : Bool) (hpos : μ.real (E ⁻¹' {e}) ≠ 0) :
    ∫ ω in E ⁻¹' {e}, Y ω ∂μ =
      μ.real (E ⁻¹' {e}) * ∫ ω, Y ω ∂μ[|E ⁻¹' {e}] := by
  rw [integral_cond_eq_inv_mul, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

/-- The `false`-recording joint mass in terms of the `true`-recording propensity. -/
private theorem mass_false_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E EStar : Ω → Bool)
    (hEStar : Measurable EStar) (e : Bool) :
    μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {e}) =
      (1 - propensity μ (EStar ⁻¹' {true}) E e) * μ.real (E ⁻¹' {e}) := by
  have h1 := measureReal_inter_add_sdiff (μ := μ) (s := E ⁻¹' {e})
    (hEStar (measurableSet_singleton true))
  rw [Set.sdiff_eq, ← preimage_false_eq_compl EStar] at h1
  rw [Set.inter_comm (E ⁻¹' {e}) (EStar ⁻¹' {true}),
    Set.inter_comm (E ⁻¹' {e}) (EStar ⁻¹' {false})] at h1
  have h2 := measureReal_inter_preimage_eq_propensity_mul (μ := μ)
    (T := EStar ⁻¹' {true}) (X := E) e
  linear_combination h1 - h2

/-- The recorded-stratum integral as a mass-weighted sum of the true conditional means. -/
private theorem setIntegral_post_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E EStar : Ω → Bool) (Y : Ω → ℝ) (hE : Measurable E)
    (hEStar : Measurable EStar) (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E) (j : Bool) :
    ∫ ω in EStar ⁻¹' {j}, Y ω ∂μ =
      μ.real (EStar ⁻¹' {j} ∩ E ⁻¹' {true}) * ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] +
      μ.real (EStar ⁻¹' {j} ∩ E ⁻¹' {false}) * ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] := by
  have hIt := setIntegral_eq_mass_mul_condMean μ E Y true (ne_of_gt (hEpos true))
  have hIf := setIntegral_eq_mass_mul_condMean μ E Y false (ne_of_gt (hEpos false))
  cases j
  · rw [← integral_inter_add_sdiff (hE (measurableSet_singleton true)) hYi.integrableOn,
      Set.sdiff_eq, ← preimage_false_eq_compl E,
      setIntegral_false_stratum μ E EStar Y hEStar hY hYi hnd true,
      setIntegral_false_stratum μ E EStar Y hEStar hY hYi hnd false, hIt, hIf,
      mass_false_eq μ E EStar hEStar true, mass_false_eq μ E EStar hEStar false]
    ring
  · rw [← integral_inter_add_sdiff (hE (measurableSet_singleton true)) hYi.integrableOn,
      Set.sdiff_eq, ← preimage_false_eq_compl E,
      setIntegral_inter_eq_propensity_mul hY hnd true,
      setIntegral_inter_eq_propensity_mul hY hnd false, hIt, hIf,
      measureReal_inter_preimage_eq_propensity_mul (T := EStar ⁻¹' {true}) (X := E) true,
      measureReal_inter_preimage_eq_propensity_mul (T := EStar ⁻¹' {true}) (X := E) false]
    ring

/-- The recorded conditional mean as a posterior-weighted sum of the true conditional means. -/
private theorem condMean_post_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E EStar : Ω → Bool) (Y : Ω → ℝ) (hE : Measurable E)
    (hEStar : Measurable EStar) (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E) (j : Bool) :
    ∫ ω, Y ω ∂μ[|EStar ⁻¹' {j}] =
      μ.real (EStar ⁻¹' {j} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {j}) *
          ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] +
        μ.real (EStar ⁻¹' {j} ∩ E ⁻¹' {false}) / μ.real (EStar ⁻¹' {j}) *
          ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] := by
  rw [integral_cond_eq_inv_mul,
    setIntegral_post_eq μ E EStar Y hE hEStar hY hYi hEpos hnd j]
  ring

/-- The attenuation-factor equation, with all definitions unfolded. -/
private theorem meanDifference_ratio_aux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E EStar : Ω → Bool) (Y : Ω → ℝ) (hE : Measurable E)
    (hEStar : Measurable EStar) (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hEStarpos : ∀ j : Bool, 0 < μ.real (EStar ⁻¹' {j}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E)
    (hβ : ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] ≠ 0) :
    (∫ ω, Y ω ∂μ[|EStar ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|EStar ⁻¹' {false}]) /
        (∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}]) =
      ppv (μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {true}) E true,
        propensity μ (EStar ⁻¹' {false}) E false) +
        ppv (1 - μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {false}) E false,
          propensity μ (EStar ⁻¹' {true}) E true) - 1 := by
  have hst : μ.real (EStar ⁻¹' {true}) ≠ 0 := ne_of_gt (hEStarpos true)
  have hsf : μ.real (EStar ⁻¹' {false}) ≠ 0 := ne_of_gt (hEStarpos false)
  have hAt : μ.real (E ⁻¹' {true}) + μ.real (E ⁻¹' {false}) = 1 := by
    simpa only [← preimage_false_eq_compl E] using
      probReal_add_probReal_compl (μ := μ) (hE (measurableSet_singleton true))
  have haf : μ.real (E ⁻¹' {false}) = 1 - μ.real (E ⁻¹' {true}) := by
    linear_combination hAt
  have h2t := measureReal_inter_add_sdiff (μ := μ) (s := EStar ⁻¹' {true})
    (hE (measurableSet_singleton true))
  rw [Set.sdiff_eq, ← preimage_false_eq_compl E] at h2t
  have h2f := measureReal_inter_add_sdiff (μ := μ) (s := EStar ⁻¹' {false})
    (hE (measurableSet_singleton true))
  rw [Set.sdiff_eq, ← preimage_false_eq_compl E] at h2f
  have hnum_t : μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {true}) =
      μ.real (E ⁻¹' {true}) * propensity μ (EStar ⁻¹' {true}) E true := by
    have h := measureReal_inter_preimage_eq_propensity_mul (μ := μ)
      (T := EStar ⁻¹' {true}) (X := E) true
    linear_combination h
  have hsp_mass : μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {false}) =
      μ.real (E ⁻¹' {false}) * propensity μ (EStar ⁻¹' {false}) E false := by
    have h := measureReal_inter_preimage_eq_propensity_mul (μ := μ)
      (T := EStar ⁻¹' {false}) (X := E) false
    linear_combination h
  have hstrat_f := measureReal_inter_add_sdiff (μ := μ) (s := E ⁻¹' {false})
    (hEStar (measurableSet_singleton true))
  rw [Set.sdiff_eq, ← preimage_false_eq_compl EStar] at hstrat_f
  rw [Set.inter_comm (E ⁻¹' {false}) (EStar ⁻¹' {true}),
    Set.inter_comm (E ⁻¹' {false}) (EStar ⁻¹' {false})] at hstrat_f
  have hM2t : μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {false}) =
      (1 - μ.real (E ⁻¹' {true})) * (1 - propensity μ (EStar ⁻¹' {false}) E false) := by
    have e1 : μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {false}) = μ.real (E ⁻¹' {false}) -
        propensity μ (EStar ⁻¹' {false}) E false * μ.real (E ⁻¹' {false}) := by
      linear_combination hstrat_f - hsp_mass
    rw [e1, haf]
    ring
  have hden_t : μ.real (EStar ⁻¹' {true}) = μ.real (E ⁻¹' {true}) *
      propensity μ (EStar ⁻¹' {true}) E true +
      (1 - μ.real (E ⁻¹' {true})) * (1 - propensity μ (EStar ⁻¹' {false}) E false) := by
    linear_combination -h2t + hnum_t + hM2t
  have hppv_t : ppv (μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {true}) E true,
      propensity μ (EStar ⁻¹' {false}) E false) =
      μ.real (E ⁻¹' {true}) * propensity μ (EStar ⁻¹' {true}) E true /
        (μ.real (E ⁻¹' {true}) * propensity μ (EStar ⁻¹' {true}) E true +
          (1 - μ.real (E ⁻¹' {true})) * (1 - propensity μ (EStar ⁻¹' {false}) E false)) :=
    rfl
  have hw1 : μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {true}) =
      ppv (μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {true}) E true,
        propensity μ (EStar ⁻¹' {false}) E false) := by
    rw [hppv_t, hnum_t, hden_t]
  have hnum_f : μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {false}) =
      (1 - μ.real (E ⁻¹' {true})) * propensity μ (EStar ⁻¹' {false}) E false := by
    rw [hsp_mass, haf]
  have hstrat_t := measureReal_inter_add_sdiff (μ := μ) (s := E ⁻¹' {true})
    (hEStar (measurableSet_singleton true))
  rw [Set.sdiff_eq, ← preimage_false_eq_compl EStar] at hstrat_t
  rw [Set.inter_comm (E ⁻¹' {true}) (EStar ⁻¹' {true}),
    Set.inter_comm (E ⁻¹' {true}) (EStar ⁻¹' {false})] at hstrat_t
  have hM1f : μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) =
      (1 - (1 - μ.real (E ⁻¹' {true}))) * (1 - propensity μ (EStar ⁻¹' {true}) E true) := by
    have e1 : μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) = μ.real (E ⁻¹' {true}) -
        μ.real (E ⁻¹' {true}) * propensity μ (EStar ⁻¹' {true}) E true := by
      linear_combination hstrat_t - hnum_t
    rw [e1]
    ring
  have hden_f : μ.real (EStar ⁻¹' {false}) =
      (1 - μ.real (E ⁻¹' {true})) * propensity μ (EStar ⁻¹' {false}) E false +
        (1 - (1 - μ.real (E ⁻¹' {true}))) * (1 - propensity μ (EStar ⁻¹' {true}) E true) := by
    linear_combination -h2f + hnum_f + hM1f
  have hppv_f : ppv (1 - μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {false}) E false,
      propensity μ (EStar ⁻¹' {true}) E true) =
      (1 - μ.real (E ⁻¹' {true})) * propensity μ (EStar ⁻¹' {false}) E false /
        ((1 - μ.real (E ⁻¹' {true})) * propensity μ (EStar ⁻¹' {false}) E false +
          (1 - (1 - μ.real (E ⁻¹' {true}))) * (1 - propensity μ (EStar ⁻¹' {true}) E true)) :=
    rfl
  have hwn : ppv (1 - μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {false}) E false,
      propensity μ (EStar ⁻¹' {true}) E true) =
      μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {false}) / μ.real (EStar ⁻¹' {false}) := by
    rw [hppv_f, hnum_f, hden_f]
  have hcomp_f : μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {false}) +
      μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {false}) / μ.real (EStar ⁻¹' {false}) = 1 := by
    rw [← add_div, h2f, div_self hsf]
  have hc_f : μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {false}) / μ.real (EStar ⁻¹' {false}) =
      1 - μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {false}) := by
    linear_combination hcomp_f
  have hw0 : μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {false}) =
      1 - ppv (1 - μ.real (E ⁻¹' {true}), propensity μ (EStar ⁻¹' {false}) E false,
        propensity μ (EStar ⁻¹' {true}) E true) := by
    rw [hwn]
    linear_combination hcomp_f
  have hcomp_t : μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {true}) +
      μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {false}) / μ.real (EStar ⁻¹' {true}) = 1 := by
    rw [← add_div, h2t, div_self hst]
  have hc_t : μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {false}) / μ.real (EStar ⁻¹' {true}) =
      1 - μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {true}) := by
    linear_combination hcomp_t
  have hmt := condMean_post_eq μ E EStar Y hE hEStar hY hYi hEpos hnd true
  have hmf := condMean_post_eq μ E EStar Y hE hEStar hY hYi hEpos hnd false
  have Ht : ∫ ω, Y ω ∂μ[|EStar ⁻¹' {true}] =
      μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {true}) *
          ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] +
        (1 - μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {true})) *
          ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] := by
    rw [hmt, hc_t]
  have Hf : ∫ ω, Y ω ∂μ[|EStar ⁻¹' {false}] =
      μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {false}) *
          ∫ ω, Y ω ∂μ[|E ⁻¹' {true}] +
        (1 - μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {false})) *
          ∫ ω, Y ω ∂μ[|E ⁻¹' {false}] := by
    rw [hmf, hc_f]
  have Hβ : ∫ ω, Y ω ∂μ[|EStar ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|EStar ⁻¹' {false}] =
      (μ.real (EStar ⁻¹' {true} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {true}) -
        μ.real (EStar ⁻¹' {false} ∩ E ⁻¹' {true}) / μ.real (EStar ⁻¹' {false})) *
        (∫ ω, Y ω ∂μ[|E ⁻¹' {true}] - ∫ ω, Y ω ∂μ[|E ⁻¹' {false}]) := by
    linear_combination Ht - Hf
  rw [Hβ, hw1, hw0, div_eq_iff hβ]
  ring

end Domains.Biology.MisclassifiedExposure

namespace WantedExt.Biology.MisclassifiedExposureWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality
open MathlibExt.Biology.Diagnostics.BinaryObservation

/-- Nondifferential recording of a binary exposure changes its mean-difference coefficient by
`βStar / β = p + n - 1` when `β ≠ 0`. The conditional means `m` and `mStar` are expectations
under the corresponding conditional measures; their differences are the exposure coefficients
in single-binary-covariate linear regressions with intercept.

Here `π`, `se`, and `sp` are prevalence, sensitivity, and specificity from the joint law of
`E` and `EStar`. Bayes' formula gives the predictive probabilities
`p = P(E = true | EStar = true) = ppv (π, se, sp)` and
`n = P(E = false | EStar = false) = ppv (1 - π, sp, se)`.
Both values of each binary variable have positive probability. The measurable random-variable
hypotheses make the conditioning events and outcome events measurable, as required by
`CondIndepDiscrete` and the finite-stratum integration prerequisites.

Source: ATLAS, "How a misclassified binary exposure changes a mean difference",
https://github.com/facebookresearch/atlas-lean. -/
public theorem meanDifference_ratio_eq_ppv_add_npv_sub_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E EStar : Ω → Bool) (Y : Ω → ℝ)
    (hE : Measurable E) (hEStar : Measurable EStar)
    (hY : Measurable Y) (hYi : Integrable Y μ)
    (hEpos : ∀ e : Bool, 0 < μ.real (E ⁻¹' {e}))
    (hEStarpos : ∀ j : Bool, 0 < μ.real (EStar ⁻¹' {j}))
    (hnd : CondIndepDiscrete μ (EStar ⁻¹' {true}) Y E) :
    let m := fun e : Bool => ∫ ω, Y ω ∂μ[|E ⁻¹' {e}]
    let mStar := fun j : Bool => ∫ ω, Y ω ∂μ[|EStar ⁻¹' {j}]
    let β := m true - m false
    let βStar := mStar true - mStar false
    let π := μ.real (E ⁻¹' {true})
    let se := propensity μ (EStar ⁻¹' {true}) E true
    let sp := propensity μ (EStar ⁻¹' {false}) E false
    let p := ppv (π, se, sp)
    let n := ppv (1 - π, sp, se)
    ∀ (hβ : β ≠ 0), βStar / β = p + n - 1
    := by
  intro _ _ _ _ _ _ _ _ _ hβ
  exact Domains.Biology.MisclassifiedExposure.meanDifference_ratio_aux μ E EStar Y hE hEStar hY hYi
    hEpos hEStarpos hnd hβ

end WantedExt.Biology.MisclassifiedExposureWanted
