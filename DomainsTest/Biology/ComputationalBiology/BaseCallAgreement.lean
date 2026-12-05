/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.BaseCallAgreement
import Domains.Biology.ComputationalBiology.PhredQuality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the observed agreement probability of two independent base calls
-/

open MeasureTheory ProbabilityTheory
open Domains.Biology.ComputationalBiology.BaseCallAgreement
open Domains.Biology.ComputationalBiology.PhredQuality
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination

namespace BaseCallAgreementTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Two calls of Phred quality `20` and `30`, error probabilities `1 / 100` and `1 / 1000`, agree
with probability `9272 / 9375`, and when they agree the shared call is the true base with
probability `296703 / 296704`. -/
example [IsProbabilityMeasure μ] {X Y : Ω → Fin 4} {t : Fin 4} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y μ)
    (hex : μ.real {ω | X ω ≠ t} = phredErrorProb 20)
    (hey : μ.real {ω | Y ω ≠ t} = phredErrorProb 30)
    (hXu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | X ω = b} = μ.real {ω | X ω = c})
    (hYu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | Y ω = b} = μ.real {ω | Y ω = c}) :
    μ.real {ω | X ω = Y ω} = 9272 / 9375 ∧ μ.real {ω | X ω ≠ Y ω} = 103 / 9375 ∧
      (μ[|{ω | X ω = Y ω}]).real {ω | X ω = t} = 296703 / 296704 := by
  have h20 : phredErrorProb 20 = 1 / 100 := by
    rw [phredScore_spec.2.1.2.1]
    norm_num
  have h30 : phredErrorProb 30 = 1 / 1000 := by
    rw [phredScore_spec.2.1.2.2.1]
    norm_num
  rw [h20] at hex
  rw [h30] at hey
  obtain ⟨h₁, h₂, h₃⟩ := measureReal_eq_and_ne_and_cond_eq hX hY hXY hex hey hXu hYu
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁]
    norm_num
  · rw [h₂]
    norm_num
  · rw [h₃]
    norm_num

/-- Two error-free calls always agree on the true base. -/
example [IsProbabilityMeasure μ] {X Y : Ω → Fin 4} {t : Fin 4} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y μ) (hex : μ.real {ω | X ω ≠ t} = 0)
    (hey : μ.real {ω | Y ω ≠ t} = 0)
    (hXu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | X ω = b} = μ.real {ω | X ω = c})
    (hYu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | Y ω = b} = μ.real {ω | Y ω = c}) :
    μ.real {ω | X ω = Y ω} = 1 ∧ (μ[|{ω | X ω = Y ω}]).real {ω | X ω = t} = 1 := by
  obtain ⟨h₁, -, h₃⟩ := measureReal_eq_and_ne_and_cond_eq hX hY hXY hex hey hXu hYu
  exact ⟨by rw [h₁]; norm_num, by rw [h₃]; norm_num⟩

/-- Two calls that are always wrong agree with probability `1 / 3`, and never on the true base. -/
example [IsProbabilityMeasure μ] {X Y : Ω → Fin 4} {t : Fin 4} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y μ) (hex : μ.real {ω | X ω ≠ t} = 1)
    (hey : μ.real {ω | Y ω ≠ t} = 1)
    (hXu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | X ω = b} = μ.real {ω | X ω = c})
    (hYu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | Y ω = b} = μ.real {ω | Y ω = c}) :
    μ.real {ω | X ω = Y ω} = 1 / 3 ∧ (μ[|{ω | X ω = Y ω}]).real {ω | X ω = t} = 0 := by
  obtain ⟨h₁, -, h₃⟩ := measureReal_eq_and_ne_and_cond_eq hX hY hXY hex hey hXu hYu
  exact ⟨by rw [h₁]; norm_num, by rw [h₃]; norm_num⟩

/-- The edge case of the conditional identity: if one call is always right and the other always
wrong, the calls never agree, conditioning on their agreement gives the zero measure, and both
sides of the identity are `0`. -/
example [IsProbabilityMeasure μ] {X Y : Ω → Fin 4} {t : Fin 4} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y μ) (hex : μ.real {ω | X ω ≠ t} = 0)
    (hey : μ.real {ω | Y ω ≠ t} = 1)
    (hXu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | X ω = b} = μ.real {ω | X ω = c})
    (hYu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | Y ω = b} = μ.real {ω | Y ω = c}) :
    μ.real {ω | X ω = Y ω} = 0 ∧ μ[|{ω | X ω = Y ω}] = 0 ∧
      (μ[|{ω | X ω = Y ω}]).real {ω | X ω = t} = 0 ∧
      (1 - 0 : ℝ) * (1 - 1) / ((1 - 0) * (1 - 1) + 0 * 1 / 3) = 0 := by
  obtain ⟨h₁, -, h₃⟩ := measureReal_eq_and_ne_and_cond_eq hX hY hXY hex hey hXu hYu
  have h₀ : μ.real {ω | X ω = Y ω} = 0 := by
    rw [h₁]
    norm_num
  refine ⟨h₀, cond_eq_zero_of_meas_eq_zero ?_, by rw [h₃]; norm_num, by norm_num⟩
  rwa [measureReal_eq_zero_iff] at h₀

/-- The denominator `(1 - e_x)(1 - e_y) + e_x e_y / 3` of the conditional identity, the agreement
probability, vanishes for `e_x, e_y ∈ [0, 1]` only when one of them is `0` and the other `1`. -/
example {ex ey : ℝ} (hx₀ : 0 ≤ ex) (hx₁ : ex ≤ 1) (hy₀ : 0 ≤ ey) (hy₁ : ey ≤ 1) :
    (1 - ex) * (1 - ey) + ex * ey / 3 = 0 ↔ ex = 0 ∧ ey = 1 ∨ ex = 1 ∧ ey = 0 := by
  constructor
  · intro h
    have ha : 0 ≤ (1 - ex) * (1 - ey) := mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ ex * ey := mul_nonneg hx₀ hy₀
    have h₁ : (1 - ex) * (1 - ey) = 0 := by linarith
    have h₂ : ex * ey = 0 := by linarith
    rcases mul_eq_zero.1 h₁ with h₁ | h₁ <;> rcases mul_eq_zero.1 h₂ with h₂ | h₂
    · exact absurd h₂ (by linarith)
    · exact Or.inr ⟨by linarith, h₂⟩
    · exact Or.inl ⟨h₂, by linarith⟩
    · exact absurd h₂ (by linarith)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- With a random true base `T`, the theorem applies to the conditional measure given `T = t`. -/
example {ν : Measure Ω} [IsProbabilityMeasure ν] {T X Y : Ω → Fin 4} {t : Fin 4} {ex ey : ℝ}
    (hT : ν (T ⁻¹' {t}) ≠ 0) (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y ν[|T ⁻¹' {t}])
    (hex : (ν[|T ⁻¹' {t}]).real {ω | X ω ≠ t} = ex) (hey : (ν[|T ⁻¹' {t}]).real {ω | Y ω ≠ t} = ey)
    (hXu : ∀ b c, b ≠ t → c ≠ t →
      (ν[|T ⁻¹' {t}]).real {ω | X ω = b} = (ν[|T ⁻¹' {t}]).real {ω | X ω = c})
    (hYu : ∀ b c, b ≠ t → c ≠ t →
      (ν[|T ⁻¹' {t}]).real {ω | Y ω = b} = (ν[|T ⁻¹' {t}]).real {ω | Y ω = c}) :
    (ν[|T ⁻¹' {t}]).real {ω | X ω = Y ω} = (1 - ex) * (1 - ey) + ex * ey / 3 ∧
      (ν[|T ⁻¹' {t}]).real {ω | X ω ≠ Y ω} = ex + ey - 4 / 3 * ex * ey ∧
      ((ν[|T ⁻¹' {t}])[|{ω | X ω = Y ω}]).real {ω | X ω = t} =
        (1 - ex) * (1 - ey) / ((1 - ex) * (1 - ey) + ex * ey / 3) := by
  have := cond_isProbabilityMeasure (μ := ν) hT
  exact measureReal_eq_and_ne_and_cond_eq hX hY hXY hex hey hXu hYu

/-! ### Non-vacuity

For every true base `t` and all `e_x, e_y ∈ [0, 1]`, the two coordinates of a product of two
call laws satisfy every hypothesis of `measureReal_eq_and_ne_and_cond_eq`. -/

-- The weights of a call law: `1 - e` on the true base `t`, `e / 3` on each of the three others.
private lemma sum_callWeight (t : Fin 4) (e : ℝ) :
    ∑ b : Fin 4, (if b = t then 1 - e else e / 3) = 1 := by
  fin_cases t <;> simp [Fin.sum_univ_four] <;> ring

-- The law of a call with true base `t` and error probability `e ∈ [0, 1]`.
private noncomputable def callPMF (t : Fin 4) {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ 1) : PMF (Fin 4) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b = t then 1 - e else e / 3)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ by split_ifs <;> linarith, sum_callWeight,
      ENNReal.ofReal_one])

private lemma callPMF_real_singleton (t : Fin 4) {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ 1) (b : Fin 4) :
    (callPMF t he₀ he₁).toMeasure.real {b} = if b = t then 1 - e else e / 3 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), callPMF,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]

-- Under a product of probability measures, the coordinates have the factors as laws.
private lemma prod_real_fst {ν₁ ν₂ : Measure (Fin 4)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (s : Set (Fin 4)) :
    (ν₁.prod ν₂).real {ω | ω.1 ∈ s} = ν₁.real s := by
  rw [show {ω : Fin 4 × Fin 4 | ω.1 ∈ s} = s ×ˢ Set.univ by ext; simp, measureReal_def,
    Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

private lemma prod_real_snd {ν₁ ν₂ : Measure (Fin 4)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (s : Set (Fin 4)) :
    (ν₁.prod ν₂).real {ω | ω.2 ∈ s} = ν₂.real s := by
  rw [show {ω : Fin 4 × Fin 4 | ω.2 ∈ s} = Set.univ ×ˢ s by ext; simp, measureReal_def,
    Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]

/-- Non-vacuity: for every true base `t` and all `e_x, e_y ∈ [0, 1]`, the coordinates `X` and `Y`
of the product of the call laws with error probabilities `e_x` and `e_y` satisfy the hypotheses,
so they agree with probability `(1 - e_x)(1 - e_y) + e_x e_y / 3`. -/
example (t : Fin 4) {ex ey : ℝ} (hx₀ : 0 ≤ ex) (hx₁ : ex ≤ 1) (hy₀ : 0 ≤ ey) (hy₁ : ey ≤ 1) :
    let μ := (callPMF t hx₀ hx₁).toMeasure.prod (callPMF t hy₀ hy₁).toMeasure
    IsProbabilityMeasure μ ∧ Measurable (Prod.fst : Fin 4 × Fin 4 → Fin 4) ∧
      Measurable (Prod.snd : Fin 4 × Fin 4 → Fin 4) ∧ IndepFun Prod.fst Prod.snd μ ∧
      μ.real {ω | ω.1 ≠ t} = ex ∧ μ.real {ω | ω.2 ≠ t} = ey ∧
      (∀ b c, b ≠ t → c ≠ t → μ.real {ω | ω.1 = b} = μ.real {ω | ω.1 = c}) ∧
      (∀ b c, b ≠ t → c ≠ t → μ.real {ω | ω.2 = b} = μ.real {ω | ω.2 = c}) ∧
      μ.real {ω | ω.1 = ω.2} = (1 - ex) * (1 - ey) + ex * ey / 3 := by
  intro μ
  have hind : IndepFun Prod.fst Prod.snd μ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).2 ?_
    simp [μ, Measure.map_fst_prod, Measure.map_snd_prod]
  -- The probability that a coordinate is a given base, and that it is wrong.
  have hfst : ∀ b, μ.real {ω | ω.1 = b} = if b = t then 1 - ex else ex / 3 := fun b ↦
    (prod_real_fst (s := {b})).trans (callPMF_real_singleton t hx₀ hx₁ b)
  have hsnd : ∀ b, μ.real {ω | ω.2 = b} = if b = t then 1 - ey else ey / 3 := fun b ↦
    (prod_real_snd (s := {b})).trans (callPMF_real_singleton t hy₀ hy₁ b)
  have hfst' : μ.real {ω | ω.1 ≠ t} = ex := by
    rw [show {ω : Fin 4 × Fin 4 | ω.1 ≠ t} = {ω | ω.1 ∈ ({t} : Set (Fin 4))ᶜ} by rfl,
      prod_real_fst, probReal_compl_eq_one_sub (measurableSet_singleton t),
      callPMF_real_singleton, ite_eq_left rfl, sub_sub_cancel]
  have hsnd' : μ.real {ω | ω.2 ≠ t} = ey := by
    rw [show {ω : Fin 4 × Fin 4 | ω.2 ≠ t} = {ω | ω.2 ∈ ({t} : Set (Fin 4))ᶜ} by rfl,
      prod_real_snd, probReal_compl_eq_one_sub (measurableSet_singleton t),
      callPMF_real_singleton, ite_eq_left rfl, sub_sub_cancel]
  have hXu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | ω.1 = b} = μ.real {ω | ω.1 = c} :=
    fun b c hb hc ↦ by rw [hfst, hfst, ite_eq_right hb, ite_eq_right hc]
  have hYu : ∀ b c, b ≠ t → c ≠ t → μ.real {ω | ω.2 = b} = μ.real {ω | ω.2 = c} :=
    fun b c hb hc ↦ by rw [hsnd, hsnd, ite_eq_right hb, ite_eq_right hc]
  exact ⟨inferInstance, measurable_fst, measurable_snd, hind, hfst', hsnd', hXu, hYu,
    (measureReal_eq_and_ne_and_cond_eq measurable_fst measurable_snd hind hfst' hsnd' hXu
      hYu).1⟩

end BaseCallAgreementTest
