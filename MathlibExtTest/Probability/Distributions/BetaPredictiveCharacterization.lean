/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaPredictiveCharacterization
import MathlibExt.Probability.Distributions.BetaMeasurable
import Mathlib.Tactic

/-! # Boundary atoms and Bernoulli prediction -/

noncomputable section
open ProbabilityTheory ProbabilityTheory.BernoulliPrediction MeasureTheory Set
open scoped NNReal ENNReal
namespace MathlibExtTest.Probability.BetaPredictiveCharacterization

private abbrev B := betaMeasure 1 1
private instance : IsProbabilityMeasure B := isProbabilityMeasureBeta (by norm_num) (by norm_num)
private abbrev c : ℝ≥0 := 1 / 2
private abbrev M := c • B + c • Measure.dirac (0 : ℝ)
private instance : IsProbabilityMeasure M where
  measure_univ := by
    change (c • B + c • Measure.dirac (0 : ℝ)) univ = 1
    have hc : c + c = 1 := by apply NNReal.eq; norm_num [c]
    simp only [add_apply, smul_apply, measure_univ]; change (c : ℝ≥0∞) * 1 + c * 1 = 1
    simp only [mul_one]; exact_mod_cast hc

private lemma supported : ∀ᵐ x ∂M, x ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]; change M (Icc (0 : ℝ) 1)ᶜ = 0
  have hb : B (Icc (0 : ℝ) 1)ᶜ = 0 := ae_iff.1 ((ae_mem_Ioo_betaMeasure 1 1).mono
    fun x hx ↦ show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2.le⟩)
  simp [M, smul_apply, hb]

-- The atom at zero is invisible once there has been a success.
example (n : ℕ) : nextSuccess M (1 + n) 0 = (2 + n) / (3 + n) := by
  have H : ∀ n : ℕ, nextSuccess M (1 + n) 0 = (1 + (1 + n : ℕ)) / (1 + 1 + (1 + n : ℕ) + (0 : ℕ)) :=
    (nextSuccess_after_history_iff supported (a := 1) (b := 1)
      (by norm_num) (by norm_num) 1 0).2 <| by
      refine ⟨c, by positivity, ?_⟩
      have hb : B.restrict ({0}ᶜ : Set ℝ) = B := Measure.restrict_eq_self_of_ae_mem
        ((ae_mem_Ioo_betaMeasure 1 1).mono fun x hx ↦ hx.1.ne')
      have he : {x : ℝ | (1 = 0 ∨ x ≠ 0) ∧ (0 = 0 ∨ x ≠ 1)} = {0}ᶜ := by ext; simp
      have hz : (Measure.dirac (0 : ℝ)).restrict {0}ᶜ = 0 := Measure.restrict_eq_zero.2 (by simp)
      rw [he, M, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, hb, hz,
        smul_zero, add_zero]
  convert H n using 1; push_cast; ring

-- Before any data, this mixture predicts 1/4, not the uniform prior's 1/2.
example : nextSuccess M 0 0 = 1 / 4 := by
  simp only [nextSuccess, zero_add, pow_one, pow_zero, mul_one, integral_const, probReal_univ,
    smul_eq_mul, div_one]
  have hB : Integrable (fun x : ℝ ↦ x) B := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [ae_mem_Ioo_betaMeasure 1 1] with x hx using by
      simpa [Real.norm_eq_abs, abs_of_pos hx.1] using hx.2.le
  have hd : Integrable (fun x : ℝ ↦ x) (Measure.dirac 0) := integrable_dirac (by finiteness)
  rw [M, integral_add_measure (hB.smul_measure_nnreal (c := c)) (hd.smul_measure_nnreal (c := c)),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac,
    integral_id_betaMeasure (by norm_num) (by norm_num)]
  norm_num [c, NNReal.smul_def]

-- The actual sampling experiment gives the same prediction with one extra trial unobserved.
example : let S : Finset (Fin 5) := {0, 1}
    let F : Finset (Fin 5) := {2}
    let P := B.prod (volume : Measure (Fin 5 → unitInterval))
    let H := {z : ℝ × (Fin 5 → unitInterval) | (∀ i ∈ S, (z.2 i : ℝ) ≤ z.1) ∧
      ∀ i ∈ F, z.1 < (z.2 i : ℝ)}
    (P[{z | (z.2 3 : ℝ) ≤ z.1} | H]).toReal = 3 / 5 := by
  intro S F P H
  rw [cond_success_eq_nextSuccess B ((ae_mem_Ioo_betaMeasure 1 1).mono fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    S F (by decide) 3 (by decide) (by decide)]
  have h := (nextSuccess_after_history_iff (μ := B) ((ae_mem_Ioo_betaMeasure 1 1).mono
    fun x hx ↦ ⟨hx.1.le, hx.2.le⟩) (a := 1) (b := 1) (by norm_num) (by norm_num) 2 1).2 <| by
      refine ⟨1, zero_lt_one, ?_⟩; rw [one_smul]
      exact Measure.restrict_eq_self_of_ae_mem ((ae_mem_Ioo_betaMeasure 1 1).mono
        fun _ hx ↦ ⟨Or.inr hx.1.ne', Or.inr hx.2.ne⟩)
  have hS : S.card = 2 := by decide
  have hF : F.card = 1 := by decide
  have h0 := h 0; norm_num at h0
  rw [hS, hF]; exact h0

-- After a success and a failure, atoms at both endpoints drop out. The finite measure
-- need not have mass one: multiplying it by a positive constant changes no prediction.
example (n : ℕ) : nextSuccess (B + Measure.dirac 0 + Measure.dirac 1) (1 + n) 1 =
    (1 + (1 + n : ℕ)) / (1 + 1 + (1 + n : ℕ) + ((1 : ℕ) : ℝ)) := by
  let E := {x : ℝ | (1 = (0 : ℕ) ∨ x ≠ 0) ∧ (1 = (0 : ℕ) ∨ x ≠ 1)}
  have hB : ∀ᵐ x ∂B, x ∈ Icc (0 : ℝ) 1 :=
    (ae_mem_Ioo_betaMeasure 1 1).mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hM : ∀ᵐ x ∂(B + Measure.dirac (0 : ℝ) + Measure.dirac 1), x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff] at hB ⊢; rw [add_apply, add_apply, hB]; simp
  apply ((nextSuccess_after_history_iff hM (a := 1) (b := 1) (by norm_num) (by norm_num) 1 1).2 ?_) n
  refine ⟨1, zero_lt_one, ?_⟩
  change (B + Measure.dirac 0 + Measure.dirac 1).restrict E = _
  have he : B.restrict E = B := Measure.restrict_eq_self_of_ae_mem
    ((ae_mem_Ioo_betaMeasure 1 1).mono fun _ hx ↦ ⟨Or.inr hx.1.ne', Or.inr hx.2.ne⟩)
  have hz : (Measure.dirac (0 : ℝ)).restrict E = 0 := Measure.restrict_eq_zero.2 (by simp [E])
  have ho : (Measure.dirac (1 : ℝ)).restrict E = 0 := Measure.restrict_eq_zero.2 (by simp [E])
  simp only [Measure.restrict_add, he, hz, ho, add_zero, one_smul]

example : nextSuccess (Measure.dirac 0) 1 0 = 0 := by simp [nextSuccess]

-- Including the empty history in the all-success run singles out the uniform beta law.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (h : ∀ n : ℕ, nextSuccess μ n 0 = (n + 1 : ℝ) / (n + 2)) : μ = betaMeasure 1 1 := by
  apply (betaMeasure_iff_all_success hμ (by norm_num) (by norm_num)).2
  intro n; rw [h]; ring

end MathlibExtTest.Probability.BetaPredictiveCharacterization
