/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.MultilevelMonteCarlo
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MathlibExt.Analysis.Numerical.MultilevelMonteCarlo
open MeasureTheory ProbabilityTheory
open scoped BigOperators

-- For the same tolerance these are the three different factors beyond ε⁻².
example : levelFactor (1 / 2) 2 (Real.exp (-2)) = 1 := by
  norm_num [levelFactor]

example : levelFactor (1 / 2) 1 (Real.exp (-2)) = 4 := by
  norm_num [levelFactor, Real.log_exp]

example : levelFactor (1 / 2) (1 / 2) (Real.exp (-2)) = Real.exp 2 := by
  norm_num [levelFactor, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

-- Use the theorem at the bias threshold α = 1/2, with M = 16 and a non-unit T = 4.
-- The profile uses zero deterministic estimates, and pays exactly the modeled cost per level.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : ∀ L : ℕ, iIndepFun (fun (_ : Fin (L + 1)) (_ : Ω) => (0 : ℝ)) μ) :
    ∃ K > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : Fin (L + 1) → ℕ), (∀ i, 0 < N i) ∧
        (∑ i, (N i : ℝ) / (4 / (16 : ℝ) ^ (i : ℕ))) ≤
          K * (ε ^ 2)⁻¹ * levelFactor (1 / 2) (1 / 2) ε := by
  have h := exists_allocation_mse_lt_cost_le (μ := μ) (fun _ => (0 : ℝ))
    (fun _ _ => (0 : ℝ)) (memLp_const 0) (fun _ => memLp_const 0)
    (M := 16) (by norm_num) (T := 4) (α := 1 / 2) (β := 1 / 2) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    (by norm_num) le_rfl (by norm_num) zero_lt_one zero_lt_one zero_lt_one
    (fun _ => by simp <;> positivity) (fun _ _ _ _ => (0 : ℝ))
    (fun _ N i => (N i : ℝ) / (4 / (16 : ℝ) ^ (i : ℕ))) (by
      intro L N hN
      refine ⟨hIndep L, fun i => ⟨memLp_const 0, ?_, ?_, ?_⟩⟩
      · split_ifs <;> simp
      · simp <;> positivity
      · norm_num)
  obtain ⟨K, hK, hbound⟩ := h
  refine ⟨K, hK, fun ε he he' => ?_⟩
  obtain ⟨L, N, hN, _, hcost⟩ := hbound ε he he'
  exact ⟨L, N, hN, hcost⟩

private noncomputable def roundingStep (l : ℕ) : ℝ := 4 / (16 : ℝ) ^ l

private noncomputable def roundingBias (l : ℕ) : ℝ := roundingStep l ^ (1 / 2 : ℝ)

private noncomputable def roundingIncrement (l : ℕ) : ℝ :=
  roundingBias l - if l = 0 then 0 else roundingBias (l - 1)

-- At α = 1/2 and β = 2 with T = 4, the bias is a strictly positive square root of the
-- step at every finite level. The finest-level sample is mandatory and costs its inverse step.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : ∀ L : ℕ, iIndepFun (fun (_ : Fin (L + 1)) (_ : Ω) => (0 : ℝ)) μ) :
    ∃ K > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : Fin (L + 1) → ℕ), (∀ i, 0 < N i) ∧
        (∀ i, 0 < (N i : ℝ) / roundingStep i) ∧
        (∫ _ : Ω, (∑ i : Fin (L + 1), roundingIncrement i) ^ 2 ∂μ) < ε ^ 2 ∧
        (∑ i, (N i : ℝ) / roundingStep i) ≤ K * (ε ^ 2)⁻¹ := by
  have hs (l : ℕ) : 0 < roundingStep l := by unfold roundingStep; positivity
  have hp (l : ℕ) : 0 < roundingBias l := Real.rpow_pos_of_pos (hs l) _
  have h := exists_allocation_mse_lt_cost_le (μ := μ) (fun _ => (0 : ℝ))
    (fun l _ => roundingBias l) (memLp_const 0) (fun l => memLp_const (roundingBias l))
    (M := 16) (by norm_num) (T := 4) (α := 1 / 2) (β := 2) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    (by norm_num) le_rfl (by norm_num) zero_lt_one zero_lt_one zero_lt_one
    (fun l => by
      change |(∫ _ : Ω, roundingBias l - 0 ∂μ)| ≤ 1 * roundingStep l ^ (1 / 2 : ℝ)
      simp only [sub_zero, integral_const, measureReal_def, IsProbabilityMeasure.measure_univ,
        ENNReal.toReal_one, one_smul, one_mul]
      change |roundingBias l| ≤ roundingBias l
      rw [abs_of_pos (hp l)])
    (fun _ _ i _ => roundingIncrement i) (fun _ N i => (N i : ℝ) / roundingStep i) (by
      intro L N hN
      refine ⟨?_, fun i => ⟨memLp_const (roundingIncrement i), ?_, ?_, ?_⟩⟩
      · exact (hIndep L).comp (fun i (_ : ℝ) => roundingIncrement i) (fun _ => measurable_const)
      · simp [roundingIncrement]
      · have hzero : AEStronglyMeasurable (fun _ : Ω => (0 : ℝ)) μ := aestronglyMeasurable_const
        have hv : variance (fun _ : Ω => roundingIncrement i) μ = 0 := by
          simpa using variance_sub_const hzero (-roundingIncrement i)
        rw [hv]
        have hNi : 0 < (N i : ℝ) := by exact_mod_cast hN i
        positivity
      · simp [roundingStep])
  obtain ⟨K, hK, hbound⟩ := h
  refine ⟨K, hK, fun ε he he' => ?_⟩
  obtain ⟨L, N, hN, hmse, hcost⟩ := hbound ε he he'
  refine ⟨L, N, hN, fun i => div_pos (by exact_mod_cast hN i) (hs i), ?_, ?_⟩
  · simpa using hmse
  · norm_num [levelFactor] at hcost
    exact hcost
