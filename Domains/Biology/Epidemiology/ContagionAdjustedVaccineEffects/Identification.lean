/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects.Model
import Mathlib.Tactic.Ring

/-!
# Valid identification steps for infection outcomes in a partnership

These identities use the actual infection-time decomposition and conditioning measures.
The post-exposure mixture below uses the potential residual in the at-risk population: it
does not replace it by an observed conditional risk on the strength of pairwise independence.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

public section

namespace Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects
namespace Partnership

variable {Ω C : Type*} [MeasurableSpace Ω]

private theorem setArm_same (x : Assignment) (i : Bool) : setArm i (arm i x) x = x := by
  cases i <;> rfl

private theorem arm_setArm_partner (x : Assignment) (i a : Bool) :
    arm i (setArm (!i) a x) = arm i x := by
  cases i <;> rfl

omit [MeasurableSpace Ω] in
/-- At or before the assigned partner infection time, prior infection is exactly prior outside
infection, pointwise. Both events use a strict comparison with the horizon.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Eq. (2) and Theorem 1](https://arxiv.org/abs/1912.04151v2).

The pointwise equivalence is derived here from the time decomposition and nonnegative residual. -/
theorem controlledTime_lt_iff_before (P : Partnership Ω C) (i : Bool) (x : Assignment)
    {t w : ℝ≥0∞} (ht : t ≤ w) (ω : Ω) :
    P.controlledTime i w x ω < t ↔ P.outsideTime i x ω < t := by
  unfold controlledTime
  by_cases h : P.outsideTime i x ω < w
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hl : w ≤ w + P.residualTime i w x ω := le_self_add
    have hr : w ≤ P.outsideTime i x ω := le_of_not_gt h
    exact iff_of_false (not_lt_of_ge (ht.trans hl)) (not_lt_of_ge (ht.trans hr))

/-- At or before the fixed exposure time, the controlled risk is the outside-time risk under
the same measure. In particular the conclusion holds in any covariate stratum.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Theorem 1, pre-exposure case](https://arxiv.org/abs/1912.04151v2).

This identity for an arbitrary measure is derived here from the pointwise equivalence. -/
theorem controlledRisk_before (P : Partnership Ω C) (μ : Measure Ω) (i : Bool)
    (x : Assignment) {t w : ℝ≥0∞} (ht : t ≤ w) :
    risk μ (P.controlledTime i w x) t = risk μ (P.outsideTime i x) t := by
  unfold risk
  congr 1
  ext ω
  exact controlledTime_lt_iff_before P i x ht ω

omit [MeasurableSpace Ω] in
/-- In the absence of a tie between the two outside times, the earlier observed infection time
is the earlier outside time. No assumption is made on the residual times beyond nonnegativity.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Eq. (1)](https://arxiv.org/abs/1912.04151v2).

Derived here by applying the decomposition to both partners, before any hazard calculation. -/
theorem min_observedTime_eq_min_actualOutside (P : Partnership Ω C) (i : Bool) (ω : Ω)
    (h : P.actualOutside i ω ≠ P.actualOutside (!i) ω) :
    min (P.observedTime i ω) (P.observedTime (!i) ω) =
      min (P.actualOutside i ω) (P.actualOutside (!i) ω) := by
  unfold observedTime
  simp only [Bool.not_not]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt, min_eq_left hlt.le, min_eq_left le_self_add]
  · rw [ite_eq_right hgt.not_gt, ite_eq_left hgt, min_eq_right hgt.le, min_eq_right le_self_add]

/-- After the partner's fixed infection time, controlled risk is outside infection before `w`
plus the fraction not yet infected times the risk from the potential residual in that fraction.
This keeps the conditioning on the at-risk event; it does not identify that residual law with
an observed conditional law.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Eq. (2) and proof of Theorem 1](https://arxiv.org/abs/1912.04151v2).

Derived here by the law of total probability on the actual partition `Wᵢ < w` and `w ≤ Wᵢ`. -/
theorem controlledRisk_after (P : Partnership Ω C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (i : Bool) (x : Assignment) {t w : ℝ≥0∞} (ht : w < t)
    (hW : Measurable (P.outsideTime i x)) :
    risk μ (P.controlledTime i w x) t = risk μ (P.outsideTime i x) w +
      (1 - risk μ (P.outsideTime i x) w) *
        risk (μ[|{ω | w ≤ P.outsideTime i x ω}]) (fun ω => w + P.residualTime i w x ω) t := by
  let A := P.outsideTime i x ⁻¹' Iio w
  let B := (fun ω => w + P.residualTime i w x ω) ⁻¹' Iio t
  have hA : MeasurableSet A := hW measurableSet_Iio
  have he : P.controlledTime i w x ⁻¹' Iio t = A ∪ (Aᶜ ∩ B) := by
    ext ω
    by_cases h : P.outsideTime i x ω < w
    · simp [A, B, controlledTime, h, h.trans ht]
    · simp [A, B, controlledTime, h]
  have hcomp : Aᶜ = {ω | w ≤ P.outsideTime i x ω} := by
    ext ω
    simp [A, not_lt]
  have hm : (μ[|Aᶜ]).real B * μ.real Aᶜ = μ.real (Aᶜ ∩ B) := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (cond_mul_eq_inter hA.compl B μ)
  have hmass : μ.real Aᶜ = 1 - μ.real A := by
    rw [measureReal_compl hA, probReal_univ]
  unfold risk
  rw [he, measureReal_union' (disjoint_compl_right.mono_right inter_subset_left) hA,
    ← hm, hmass, hcomp, mul_comm]

/-- Where the realized partner outside time is positive, consistency makes the observed
infection time agree with the natural potential time in the observed assignment. The agreement
is almost everywhere on the study measure.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Eqs. (1)–(2) and Assumption 4](https://arxiv.org/abs/1912.04151v2). -/
theorem observedTime_eq_natural_of_consistency (P : Partnership Ω C) (μ : Measure Ω)
    (hc : P.Consistency μ) (i : Bool) : ∀ᵐ ω ∂μ, 0 < P.actualOutside (!i) ω →
    P.observedTime i ω = P.naturalTime i (arm (!i) (P.treatment ω)) (P.treatment ω) ω := by
  filter_upwards [hc.outside_consistent i, hc.outside_consistent (!i), hc.residual_consistent i]
    with ω hi hj hz
  intro hpos
  unfold observedTime naturalTime controlledTime
  rw [setArm_same, ← hi, ← hj, hz hpos]

/-- Within the assigned treatment cell, the natural risk in that cell equals the observed risk,
by consistency. This statement does not remove the treatment conditioning from the potential
outcome. The partner's outside time is positive almost everywhere, the domain of the residual
consistency condition.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Assumption 4 and proof of Corollary 1](https://arxiv.org/abs/1912.04151v2). -/
theorem observedRisk_eq_naturalRisk_within_arm (P : Partnership Ω C) (μ : Measure Ω)
    (hc : P.Consistency μ) (hX : Measurable P.treatment) (i : Bool) (x : Assignment)
    (t : ℝ≥0∞) (hpos : ∀ᵐ ω ∂μ, 0 < P.actualOutside (!i) ω) :
    risk (μ[|P.treatment ⁻¹' {x}]) (P.observedTime i) t =
      risk (μ[|P.treatment ⁻¹' {x}]) (P.naturalTime i (arm (!i) x) x) t := by
  let A := P.treatment ⁻¹' {x}
  have hA : MeasurableSet A := hX (measurableSet_singleton x)
  have h_ac : μ[|A] ≪ μ := cond_absolutelyContinuous
  have he : P.observedTime i =ᵐ[μ[|A]] P.naturalTime i (arm (!i) x) x := by
    filter_upwards [h_ac.ae_le (observedTime_eq_natural_of_consistency P μ hc i),
      h_ac.ae_le hpos, ae_cond_mem hA] with ω hω hp hcell
    change P.treatment ω = x at hcell
    simpa only [hcell] using hω hp
  simp only [risk, measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [he] with ω hω
  simp only [Set.mem_preimage, hω]

/-- When integrating a controlled risk against a partner-time law, restricting integration to
partner times at most `t` leaves out the tail mass times the outside risk at `t`. The identity
requires the integral to exist; it is not a cross-world exchangeability assertion.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Theorem 1 and Corollary 1](https://arxiv.org/abs/1912.04151v2).

The tail correction is derived here from the pre-exposure case of Theorem 1. The appendix's
natural-outcome calculation integrates over the entire time domain. -/
theorem integral_controlledRisk_eq_head_add_tail (P : Partnership Ω C) (μ : Measure Ω)
    (ν : Measure ℝ≥0∞) (i : Bool) (x : Assignment) (t : ℝ≥0∞)
    (h : Integrable (fun w => risk μ (P.controlledTime i w x) t) ν) :
    (∫ w, risk μ (P.controlledTime i w x) t ∂ν) =
      (∫ w in Iic t, risk μ (P.controlledTime i w x) t ∂ν) +
        ν.real (Ioi t) * risk μ (P.outsideTime i x) t := by
  have htail : (∫ w in Ioi t, risk μ (P.controlledTime i w x) t ∂ν) =
      ν.real (Ioi t) * risk μ (P.outsideTime i x) t := by
    calc
      _ = ∫ _w in Ioi t, risk μ (P.outsideTime i x) t ∂ν := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro w hw
        exact controlledRisk_before P μ i x (le_of_lt hw)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  rw [← integral_add_compl measurableSet_Iic h, compl_Iic, htail]

/-- Under the outside-time exclusion restriction, a partner's vaccine has zero controlled
infectiousness effect when their infection time is at or after the outcome horizon.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Assumption 1, Eq. (2) and Definition 3](https://arxiv.org/abs/1912.04151v2).

Derived here by applying the pre-exposure identity to the two arms. -/
theorem infectiousnessEffect_eq_zero_before (P : Partnership Ω C) (μ : Measure Ω) (i : Bool)
    (x : Assignment) {t w : ℝ≥0∞} (ht : t ≤ w)
    (hexcl : ∀ y, P.outsideTime i y =ᵐ[μ] P.ownOutside i (arm i y)) :
    P.infectiousnessEffect μ i t w x = 0 := by
  unfold infectiousnessEffect
  rw [controlledRisk_before P μ i _ ht, controlledRisk_before P μ i _ ht]
  have ha := hexcl (setArm (!i) true x)
  have hb := hexcl (setArm (!i) false x)
  rw [arm_setArm_partner] at ha hb
  have he := ha.trans hb.symm
  have hRisk : risk μ (P.outsideTime i (setArm (!i) true x)) t =
      risk μ (P.outsideTime i (setArm (!i) false x)) t := by
    simp only [risk, measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [he] with ω hω
    simp only [mem_preimage, hω]
  rw [hRisk, sub_self]

/-- For a positive-mass own-treatment arm, its attack rate is the mixture of the two partner-arm
risks, weighted by the conditional partner assignment probabilities. A partner cell may have
zero mass; its contribution is then zero under Mathlib's conditional measure.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §5 and Appendix proof of Theorem 2](https://arxiv.org/abs/1912.04151v2). -/
theorem attackRate_eq_partner_mixture (P : Partnership Ω C) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hX : Measurable P.treatment) (i a : Bool) (t : ℝ≥0∞)
    (hOwn : μ ((fun ω => arm i (P.treatment ω)) ⁻¹' {a}) ≠ 0) :
    P.attackRate μ i a t =
      let ν := μ[|(fun ω => arm i (P.treatment ω)) ⁻¹' {a}]
      let B := (fun ω => arm (!i) (P.treatment ω)) ⁻¹' {true}
      risk (ν[|B]) (P.observedTime i) t * ν.real B +
        risk (ν[|Bᶜ]) (P.observedTime i) t * (1 - ν.real B) := by
  let ν := μ[|(fun ω => arm i (P.treatment ω)) ⁻¹' {a}]
  let B := (fun ω => arm (!i) (P.treatment ω)) ⁻¹' {true}
  let D := P.observedTime i ⁻¹' Iio t
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure hOwn
  change ν.real D = (ν[|B]).real D * ν.real B + (ν[|Bᶜ]).real D * (1 - ν.real B)
  have hm : Measurable (fun ω => arm (!i) (P.treatment ω)) := by
    cases i
    · exact hX.snd
    · exact hX.fst
  have hB : MeasurableSet B := hm (measurableSet_singleton true)
  have hmass : ν.real Bᶜ = 1 - ν.real B := by
    rw [measureReal_compl hB, probReal_univ]
  have hmul (S : Set Ω) (hS : MeasurableSet S) :
      (ν[|S]).real D * ν.real S = ν.real (S ∩ D) := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (cond_mul_eq_inter hS D ν)
  have hsplit : ν (B ∩ D) + ν (Bᶜ ∩ D) = ν D := by
    rw [Set.inter_comm B D, Set.inter_comm Bᶜ D]
    exact measure_inter_add_sdiff D hB
  rw [← hmass, hmul B hB, hmul _ hB.compl]
  symm
  simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using
    congrArg ENNReal.toReal hsplit

/-- The ratio-scale efficacy is the negative observed direct contrast divided by the untreated
attack rate whenever the latter is nonzero. The nonzero condition keeps the ratio interpretable.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §5, attack-rate efficacy and direct effect](https://arxiv.org/abs/1912.04151v2).

The algebraic conversion between the two scales is derived here. -/
theorem attackRateEfficacy_eq_neg_directEffect_div (P : Partnership Ω C) (μ : Measure Ω)
    (i : Bool) (t : ℝ≥0∞) (h : P.attackRate μ i false t ≠ 0) :
    P.attackRateEfficacy μ i t = -(P.directEffect μ i t) / P.attackRate μ i false t := by
  unfold attackRateEfficacy directEffect
  rw [neg_sub, sub_div, div_self h]

end Partnership

/-- When the two index-treatment rows have the same cell risks `r₀,r₁`, the difference of their
attack-rate mixtures is `(r₁−r₀)(p₁−p₀)`, where `p₀,p₁` are the respective conditional probabilities
of partner treatment. This is an algebraic assertion about the cell-risk premise, not a claim
that the paper's separate exchangeability conditions identify those cell risks.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Appendix, Eq. (10)](https://arxiv.org/abs/1912.04151v2). -/
theorem attackRate_mixture_difference (r₀ r₁ p₀ p₁ : ℝ) :
    (r₁ * p₁ + r₀ * (1 - p₁)) - (r₁ * p₀ + r₀ * (1 - p₀)) =
      (r₁ - r₀) * (p₁ - p₀) := by
  ring

end Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects
