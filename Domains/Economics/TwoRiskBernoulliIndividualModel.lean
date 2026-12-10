/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-risk Bernoulli individual model

The survival law, individual means and variances, and covariance for independent, identically
distributed benefits with finite second moment and a possibly dependent indicator vector
independent of the benefit vector. Positivity and zero-or-one conditions hold almost surely.

## Main results

* `twoRiskBernoulliIndividualModel`
  gives the survival law, both means, both variances, and covariance.

## References

J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR
and CTE risk measures", *ASTIN Bulletin* 37(1):93–112 (2007), Section 4.3, model (4.4)
and Example 4.3 (the source calls the joint probabilities `a`, `b`, `c`, `d`).
https://doi.org/10.2143/AST.37.1.2020800
-/

public section

open MeasureTheory ProbabilityTheory

namespace Domains.Economics.TwoRiskBernoulliIndividualModel

private lemma indicator_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Ω → ℝ) (hI : Measurable I)
    (hv : ∀ᵐ ω ∂μ, I ω = 0 ∨ I ω = 1) :
    (∫ ω, I ω ∂μ) = μ.real {ω | I ω = 1} := by
  classical
  calc
    _ = ∫ ω, {ω | I ω = 1}.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv] with ω hω
      rcases hω with h | h <;> simp [h]
    _ = _ := by
      simpa only [smul_eq_mul, mul_one, Set.preimage, Set.mem_singleton_iff] using
        integral_indicator_const (μ := μ) (1 : ℝ) (hI (measurableSet_singleton 1))

private lemma marginal_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I J : Ω → ℝ)
    (hI : Measurable I) (hJ : Measurable J)
    (hv : ∀ᵐ ω ∂μ, J ω = 0 ∨ J ω = 1) :
    μ.real {ω | I ω = 1} = μ.real {ω | I ω = 1 ∧ J ω = 1} +
      μ.real {ω | I ω = 1 ∧ J ω = 0} := by
  have heq : {ω | I ω = 1} =ᵐ[μ]
      {ω | I ω = 1 ∧ J ω = 1} ∪ {ω | I ω = 1 ∧ J ω = 0} := by
    filter_upwards [hv] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [measureReal_congr heq]
  exact measureReal_union (Set.disjoint_left.mpr (by
    rintro ω ⟨_, h₁⟩ ⟨_, h₀⟩
    linarith)) ((hI (measurableSet_singleton _)).inter (hJ (measurableSet_singleton _)))

private lemma loss_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B I : Ω → ℝ)
    (hB : Measurable B) (hI : Measurable I)
    (hv : ∀ᵐ ω ∂μ, I ω = 0 ∨ I ω = 1) (hIB : IndepFun I B μ)
    (hBsq : MemLp B 2 μ) :
    MemLp (fun ω => I ω * B ω) 2 μ ∧
      (∫ ω, I ω * B ω ∂μ) = (∫ ω, I ω ∂μ) * (∫ ω, B ω ∂μ) ∧
      (∫ ω, (I ω * B ω) ^ 2 ∂μ) =
        (∫ ω, I ω ∂μ) * (∫ ω, B ω ^ 2 ∂μ) := by
  refine ⟨?_, hIB.integral_fun_mul_eq_mul_integral
    hI.aestronglyMeasurable hB.aestronglyMeasurable, ?_⟩
  · apply hBsq.of_le (hI.mul hB).aestronglyMeasurable
    filter_upwards [hv] with ω hω
    rcases hω with h | h <;> simp [h]
  · calc
      _ = ∫ ω, I ω * B ω ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hv] with ω hω
        rcases hω with h | h <;> simp [h]
      _ = _ := (hIB.comp measurable_id (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
        hI.aestronglyMeasurable (hB.pow_const 2).aestronglyMeasurable

private lemma survival_cells {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B₁ B₂ I₁ I₂ : Ω → ℝ)
    (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (hI₁ : Measurable I₁) (hI₂ : Measurable I₂)
    (hpos₁ : ∀ᵐ ω ∂μ, 0 < B₁ ω) (hpos₂ : ∀ᵐ ω ∂μ, 0 < B₂ ω)
    (hv₁ : ∀ᵐ ω ∂μ, I₁ ω = 0 ∨ I₁ ω = 1)
    (hv₂ : ∀ᵐ ω ∂μ, I₂ ω = 0 ∨ I₂ ω = 1)
    (hi : IndepFun (fun ω => (B₁ ω, B₂ ω)) (fun ω => (I₁ ω, I₂ ω)) μ)
    (x : ℝ) (hx : 0 ≤ x) :
    μ.real {ω | x < I₁ ω * B₁ ω + I₂ ω * B₂ ω} =
      μ.real {ω | I₁ ω = 1 ∧ I₂ ω = 1} * μ.real {ω | x < B₁ ω + B₂ ω} +
      μ.real {ω | I₁ ω = 1 ∧ I₂ ω = 0} * μ.real {ω | x < B₁ ω} +
      μ.real {ω | I₁ ω = 0 ∧ I₂ ω = 1} * μ.real {ω | x < B₂ ω} := by
  let A := {ω | x < B₁ ω + B₂ ω ∧ I₁ ω = 1 ∧ I₂ ω = 1}
  let C := {ω | x < B₁ ω ∧ I₁ ω = 1 ∧ I₂ ω = 0}
  let D := {ω | x < B₂ ω ∧ I₁ ω = 0 ∧ I₂ ω = 1}
  have heq : {ω | x < I₁ ω * B₁ ω + I₂ ω * B₂ ω} =ᵐ[μ] (A ∪ C) ∪ D := by
    filter_upwards [hpos₁, hpos₂, hv₁, hv₂] with ω _ _ h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      simp [A, C, D, h₁, h₂, not_lt_of_ge hx]
  have hC : MeasurableSet C := (measurableSet_lt measurable_const hB₁).inter
    ((hI₁ (measurableSet_singleton _)).inter (hI₂ (measurableSet_singleton _)))
  have hD : MeasurableSet D := (measurableSet_lt measurable_const hB₂).inter
    ((hI₁ (measurableSet_singleton _)).inter (hI₂ (measurableSet_singleton _)))
  have hAC : Disjoint A C := Set.disjoint_left.mpr (by
    rintro ω ⟨_, _, h₁⟩ ⟨_, _, h₀⟩
    linarith)
  have hAD : Disjoint (A ∪ C) D := Set.disjoint_left.mpr (by
    rintro ω (⟨_, h₁, _⟩ | ⟨_, h₁, _⟩) ⟨_, h₀, _⟩ <;> linarith)
  rw [measureReal_congr heq, measureReal_union hAD hD, measureReal_union hAC hC]
  have hcell (f : ℝ × ℝ → ℝ) (hf : Measurable f) (a b : ℝ) :
      μ.real {ω | x < f (B₁ ω, B₂ ω) ∧ I₁ ω = a ∧ I₂ ω = b} =
        μ.real {ω | I₁ ω = a ∧ I₂ ω = b} *
          μ.real {ω | x < f (B₁ ω, B₂ ω)} := by
    have h := (hi.comp hf measurable_id).measure_inter_preimage_eq_mul (Set.Ioi x)
      ({a} ×ˢ {b}) measurableSet_Ioi
      ((measurableSet_singleton a).prod (measurableSet_singleton b))
    simpa only [measureReal_def, ENNReal.toReal_mul, Set.preimage, Set.mem_Ioi, Set.mem_prod,
      Set.mem_singleton_iff, Set.inter_def, Set.mem_ofPred_eq, Function.comp_apply, id_eq,
      mul_comm] using congrArg ENNReal.toReal h
  dsimp only [A, C, D]
  rw [hcell (fun z => z.1 + z.2) (measurable_fst.add measurable_snd),
    hcell Prod.fst measurable_fst, hcell Prod.snd measurable_snd]

/-- The survival function, individual means and variances, and covariance of a two-risk
Bernoulli individual model. The positive benefits are independent and identically distributed,
and their vector is independent of the indicator vector. The indicators may be dependent.

All random variables are measurable, positivity and the zero-or-one indicator conditions
hold almost surely, and `MemLp B₁ 2 μ` expresses the finite-second-moment assumption.
Identical distribution gives the same mean, variance, and finite second moment for `B₂`.
The common distribution function is the CDF of the pushforward law of `B₁`.
Survival functions use strict exceedance; `barG₂` is the survival function of `B₁ + B₂`.
The six conclusions hold without requiring the individual loss variances to be positive.

Source: J. Cai and K. S. Tan, "Optimal retention for a stop-loss reinsurance under the VaR
and CTE risk measures", *ASTIN Bulletin* 37(1):93–112 (2007), Section 4.3, model (4.4)
and Example 4.3 (the source calls the joint probabilities `a`, `b`, `c`, `d`).
https://doi.org/10.2143/AST.37.1.2020800 -/
public theorem twoRiskBernoulliIndividualModel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B₁ B₂ I₁ I₂ : Ω → ℝ)
    (G : ℝ → ℝ) (m sSq p₁₁ p₁₀ p₀₁ p₀₀ : ℝ)
    (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (hI₁ : Measurable I₁) (hI₂ : Measurable I₂)
    (hB₁_pos : ∀ᵐ ω ∂μ, 0 < B₁ ω) (hB₂_pos : ∀ᵐ ω ∂μ, 0 < B₂ ω)
    (hI₁_values : ∀ᵐ ω ∂μ, I₁ ω = 0 ∨ I₁ ω = 1)
    (hI₂_values : ∀ᵐ ω ∂μ, I₂ ω = 0 ∨ I₂ ω = 1)
    (hB_indep : IndepFun B₁ B₂ μ)
    (hB_ident : IdentDistrib B₁ B₂ μ μ)
    (hBI_indep : IndepFun (fun ω => (B₁ ω, B₂ ω)) (fun ω => (I₁ ω, I₂ ω)) μ)
    (hB₁_sq : MemLp B₁ 2 μ)
    (hG : ∀ x : ℝ, G x = cdf (Measure.map B₁ μ) x)
    (hm : (∫ ω, B₁ ω ∂μ) = m) (hsSq : variance B₁ μ = sSq)
    (hp₁₁ : μ.real {ω | I₁ ω = 1 ∧ I₂ ω = 1} = p₁₁)
    (hp₁₀ : μ.real {ω | I₁ ω = 1 ∧ I₂ ω = 0} = p₁₀)
    (hp₀₁ : μ.real {ω | I₁ ω = 0 ∧ I₂ ω = 1} = p₀₁)
    (hp₀₀ : μ.real {ω | I₁ ω = 0 ∧ I₂ ω = 0} = p₀₀) :
    let X₁ : Ω → ℝ := fun ω => I₁ ω * B₁ ω
    let X₂ : Ω → ℝ := fun ω => I₂ ω * B₂ ω
    let X : Ω → ℝ := fun ω => X₁ ω + X₂ ω
    let barG : ℝ → ℝ := fun x => 1 - G x
    let barG₂ : ℝ → ℝ := fun x => μ.real {ω | x < B₁ ω + B₂ ω}
    (∀ x : ℝ, 0 ≤ x →
      μ.real {ω | x < X ω} = p₁₁ * barG₂ x + (p₁₀ + p₀₁) * barG x) ∧
    (∫ ω, X₁ ω ∂μ) = m * (p₁₁ + p₁₀) ∧
    (∫ ω, X₂ ω ∂μ) = m * (p₁₁ + p₀₁) ∧
    variance X₁ μ = (p₁₁ + p₁₀) * (sSq + m ^ 2 * (1 - p₁₁ - p₁₀)) ∧
    variance X₂ μ = (p₁₁ + p₀₁) * (sSq + m ^ 2 * (1 - p₁₁ - p₀₁)) ∧
    covariance X₁ X₂ μ = m ^ 2 * (p₁₁ - (p₁₁ + p₁₀) * (p₁₁ + p₀₁))
    := by
  cases hp₀₀
  dsimp only
  have hEI₁ : (∫ ω, I₁ ω ∂μ) = p₁₁ + p₁₀ := by
    rw [indicator_integral μ I₁ hI₁ hI₁_values,
      marginal_probability μ I₁ I₂ hI₁ hI₂ hI₂_values, hp₁₁, hp₁₀]
  have hEI₂ : (∫ ω, I₂ ω ∂μ) = p₁₁ + p₀₁ := by
    rw [indicator_integral μ I₂ hI₂ hI₂_values,
      marginal_probability μ I₂ I₁ hI₂ hI₁ hI₁_values]
    simpa only [and_comm] using congrArg₂ (· + ·) hp₁₁ hp₀₁
  have hB₂_sq := hB_ident.memLp_snd hB₁_sq
  have hm₂ : (∫ ω, B₂ ω ∂μ) = m := hB_ident.integral_eq.symm.trans hm
  have hsSq₂ : variance B₂ μ = sSq := hB_ident.variance_eq.symm.trans hsSq
  obtain ⟨hX₁, hEX₁, hEX₁sq⟩ := loss_moments μ B₁ I₁ hB₁ hI₁ hI₁_values
    (hBI_indep.symm.comp measurable_fst measurable_fst) hB₁_sq
  obtain ⟨hX₂, hEX₂, hEX₂sq⟩ := loss_moments μ B₂ I₂ hB₂ hI₂ hI₂_values
    (hBI_indep.symm.comp measurable_snd measurable_snd) hB₂_sq
  rw [hEI₁, hm] at hEX₁
  rw [hEI₁] at hEX₁sq
  rw [hEI₂, hm₂] at hEX₂
  rw [hEI₂] at hEX₂sq
  have hraw₁ : (∫ ω, B₁ ω ^ 2 ∂μ) = sSq + m ^ 2 := by
    rw [variance_eq_sub hB₁_sq, hm] at hsSq
    change (∫ ω, B₁ ω ^ 2 ∂μ) - m ^ 2 = sSq at hsSq
    linarith
  have hraw₂ : (∫ ω, B₂ ω ^ 2 ∂μ) = sSq + m ^ 2 := by
    rw [variance_eq_sub hB₂_sq, hm₂] at hsSq₂
    change (∫ ω, B₂ ω ^ 2 ∂μ) - m ^ 2 = sSq at hsSq₂
    linarith
  have hEII : (∫ ω, I₁ ω * I₂ ω ∂μ) = p₁₁ := by
    rw [indicator_integral μ (fun ω => I₁ ω * I₂ ω) (hI₁.mul hI₂) (by
      filter_upwards [hI₁_values, hI₂_values] with ω h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂])]
    refine (measureReal_congr ?_).trans hp₁₁
    filter_upwards [hI₁_values, hI₂_values] with ω h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂]
  have hEBB : (∫ ω, B₁ ω * B₂ ω ∂μ) = m ^ 2 := by
    rw [hB_indep.integral_fun_mul_eq_mul_integral
      hB₁.aestronglyMeasurable hB₂.aestronglyMeasurable, hm, hm₂, pow_two]
  have hcross : (∫ ω, (I₁ ω * B₁ ω) * (I₂ ω * B₂ ω) ∂μ) = p₁₁ * m ^ 2 := by
    calc
      _ = ∫ ω, (I₁ ω * I₂ ω) * (B₁ ω * B₂ ω) ∂μ := by
        congr 1
        funext ω
        ring
      _ = _ := by
        have hi : IndepFun (fun ω => I₁ ω * I₂ ω) (fun ω => B₁ ω * B₂ ω) μ :=
          hBI_indep.symm.comp (measurable_fst.mul measurable_snd)
            (measurable_fst.mul measurable_snd)
        rw [hi.integral_fun_mul_eq_mul_integral
          (hI₁.mul hI₂).aestronglyMeasurable (hB₁.mul hB₂).aestronglyMeasurable, hEII, hEBB]
  refine ⟨?_, by simpa only [mul_comm] using hEX₁,
    by simpa only [mul_comm] using hEX₂, ?_, ?_, ?_⟩
  · intro x hx
    have htail₁ : μ.real {ω | x < B₁ ω} = 1 - G x := by
      have hCDF : G x = μ.real {ω | B₁ ω ≤ x} := by
        rw [hG x, cdf_eq_real, measureReal_def, Measure.map_apply hB₁ measurableSet_Iic]
        rfl
      rw [hCDF]
      simpa only [Set.preimage, Set.mem_Iic, Set.compl_ofPred, not_le] using
        probReal_compl_eq_one_sub (μ := μ) (hB₁ measurableSet_Iic)
    have htail₂ : μ.real {ω | x < B₂ ω} = 1 - G x := by
      have h := congrArg ENNReal.toReal (hB_ident.measure_mem_eq (s := Set.Ioi x) measurableSet_Ioi)
      have heq : μ.real {ω | x < B₂ ω} = μ.real {ω | x < B₁ ω} := by
        simpa only [measureReal_def, Set.preimage, Set.mem_Ioi] using h.symm
      exact heq.trans htail₁
    rw [survival_cells μ B₁ B₂ I₁ I₂ hB₁ hB₂ hI₁ hI₂ hB₁_pos hB₂_pos hI₁_values hI₂_values
      hBI_indep x hx, hp₁₁, hp₁₀, hp₀₁, htail₁, htail₂]
    ring
  · rw [variance_eq_sub hX₁]
    change (∫ ω, (I₁ ω * B₁ ω) ^ 2 ∂μ) - (∫ ω, I₁ ω * B₁ ω ∂μ) ^ 2 = _
    rw [hEX₁sq, hEX₁, hraw₁]
    ring
  · rw [variance_eq_sub hX₂]
    change (∫ ω, (I₂ ω * B₂ ω) ^ 2 ∂μ) - (∫ ω, I₂ ω * B₂ ω ∂μ) ^ 2 = _
    rw [hEX₂sq, hEX₂, hraw₂]
    ring
  · rw [covariance_eq_sub hX₁ hX₂]
    change (∫ ω, (I₁ ω * B₁ ω) * (I₂ ω * B₂ ω) ∂μ) -
      (∫ ω, I₁ ω * B₁ ω ∂μ) * (∫ ω, I₂ ω * B₂ ω ∂μ) = _
    rw [hcross, hEX₁, hEX₂]
    ring

end Domains.Economics.TwoRiskBernoulliIndividualModel
