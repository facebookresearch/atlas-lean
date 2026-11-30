/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.WaldRatioWithDefiers
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization.PotentialOutcomes
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

-- Check both marginals against every joint cell, and the defier cell in particular.
example (z : Bool) (i : Fin 3) : defierLaw {(z, i)} =
    defierLaw (defierModel.instrument ⁻¹' {z}) * defierLaw ((univ : Set Bool) ×ˢ {i}) := by
  rw [defierLaw_singleton, defierLaw_arm, defierLaw_stratum, ← ENNReal.coe_mul]
  split_ifs <;> norm_num

example : defierLaw {(false, (1 : Fin 3))} = ↑(1 / 8 : ℝ≥0) ∧
    defierModel.treatment false (false, 1) = true ∧
    defierModel.treatment true (false, 1) = false := by
  rw [defierLaw_singleton, (defierModel_potentials false false false 1).1,
    (defierModel_potentials false true false 1).1]
  norm_num

-- The potential-outcome table is independent of the instrument, and exclusion holds at
-- both treatment levels. The never-taker does not contribute to the observed first stage.
example (a z d : Bool) (i : Fin 3) :
    defierModel.treatment z (a, i) = defierModel.treatment z (false, i) ∧
    defierModel.outcome z d (a, i) = defierModel.outcome false d (false, i) ∧
    Integrable (defierModel.outcome z d) defierLaw := by
  refine ⟨?_, ?_, Integrable.of_finite⟩
  · rw [(defierModel_potentials a z d i).1, (defierModel_potentials false z d i).1]
  · rw [(defierModel_potentials a z d i).2, (defierModel_potentials false false d i).2]

example (z : Bool) : defierModel.treated (z, 2) = 0 ∧ defierModel.observedOutcome (z, 2) = 0 := by
  cases z <;> simpa using defierModel_observed _ 2

-- An independent calculation: normalize the atom weights, rather than identifying
-- the whole conditioned measure as a product with a Dirac measure.
private theorem cond_atom (s : Set (Bool × Fin 3)) (hs : defierLaw s = ↑(1 / 2 : ℝ≥0))
    (a : Bool) (i : Fin 3) : (defierLaw[|s]).real {(a, i)} =
      s.indicator (fun p => if p.2 = 0 then 1 / 2 else 1 / 4) (a, i) := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, hs]
  by_cases h : (a, i) ∈ s
  · rw [indicator_of_mem h, inter_eq_right.mpr (singleton_subset_iff.mpr h), defierLaw_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    split_ifs <;> norm_num
  · rw [indicator_of_notMem h, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr h),
      measure_empty, mul_zero, ENNReal.toReal_zero]

private theorem cond_arm_integral (f : Bool × Fin 3 → ℝ) (z : Bool) :
    (∫ ω, f ω ∂defierLaw[|defierModel.instrument ⁻¹' {z}]) =
      f (z, 0) / 2 + f (z, 1) / 4 + f (z, 2) / 4 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cond_atom _ (defierLaw_arm _), smul_eq_mul]
  cases z <;> simp [defierModel_arm, Set.indicator] <;> ring

private theorem checked_arm_integrals :
    (∫ ω, defierModel.treated ω ∂defierLaw[|defierModel.instrument ⁻¹' {true}]) = 1 / 2 ∧
    (∫ ω, defierModel.treated ω ∂defierLaw[|defierModel.instrument ⁻¹' {false}]) = 1 / 4 ∧
    (∫ ω, defierModel.observedOutcome ω ∂defierLaw[|defierModel.instrument ⁻¹' {true}]) = 1 / 2 ∧
    (∫ ω, defierModel.observedOutcome ω ∂defierLaw[|defierModel.instrument ⁻¹' {false}]) = -1 / 4 := by
  simp only [cond_arm_integral, (defierModel_observed _ _).1, (defierModel_observed _ _).2]
  norm_num

-- Compute the first stage, reduced form, and actual Wald estimand from the atom sums.
example :
    (let d := defierModel.armMean defierLaw defierModel.treated
     let y := defierModel.armMean defierLaw defierModel.observedOutcome
     d true - d false = 1 / 4 ∧ y true - y false = 3 / 4 ∧
       defierModel.waldEstimand defierLaw = 3) := by
  have h (f : Bool × Fin 3 → ℝ) (z : Bool) :
      defierModel.armMean defierLaw f z =
        ∫ ω, f ω ∂defierLaw[|defierModel.instrument ⁻¹' {z}] :=
    (defierModel_armMean f z).trans (cond_arm_integral f z).symm
  obtain ⟨hd1, hd0, hy1, hy0⟩ := checked_arm_integrals
  have hD : defierModel.armMean defierLaw defierModel.treated true -
      defierModel.armMean defierLaw defierModel.treated false ≠ 0 := by
    simp only [h, hd1, hd0]
    norm_num
  have hW := (eq_div_iff hD).2 (defierModel.waldEstimand_mul_firstStage defierLaw hD)
  simp only [h, hd1, hd0, hy1, hy0] at hW ⊢
  norm_num at hW
  exact ⟨by norm_num, by norm_num, hW⟩

example (z : Bool) :
    (∫ ω, defierModel.outcome z true ω - defierModel.outcome z false ω
      ∂defierLaw[|defierModel.compliers]) = 1 := by
  have hC : defierLaw defierModel.compliers = ↑(1 / 2 : ℝ≥0) := by
    rw [defierModel_compliers, defierLaw_stratum]
    norm_num
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cond_atom _ hC,
    (defierModel_potentials _ _ _ _).2]
  norm_num [defierModel_compliers, Set.indicator]

-- Client: extract nonidentification from the two exact values.
example (z : Bool) : defierModel.waldEstimand defierLaw ≠
    ∫ ω, defierModel.outcome z true ω - defierModel.outcome z false ω
      ∂defierLaw[|defierModel.compliers] := by
  obtain ⟨_, _, _, _, _, _, _, _, hW, hC⟩ := wald_ratio_with_defiers
  rw [hW, hC z]
  norm_num
