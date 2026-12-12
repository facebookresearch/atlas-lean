/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.HomeostaticCloneSize.GIA
import Domains.Biology.Demography.HomeostaticCloneSize.GPA
import Domains.Biology.Demography.HomeostaticCloneSize.Homeostasis
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for clone-size models and survival normalization -/

open Domains.Biology.Demography.HomeostaticCloneSize Finset MeasureTheory Set
open MathlibExt.Probability.LinearBirthDeath

private noncomputable def gpa : TwoType := ⟨4, 1, 3, 1 / 4, 1 / 8, 1 / 2⟩

-- The mixed split is stored as (0,1), but it contributes to both daughter marginals.
example : daughter gpa.toRates 0 0 = 9 / 16 ∧ daughter gpa.toRates 0 1 = 7 / 16 := by
  norm_num [daughter, gpa, TwoType.toRates, Fin.sum_univ_two]

-- Rows receive cells from the mother in each column. Direct switching contributes to inflow.
example : meanMatrix gpa.toRates 0 0 = 0 ∧ meanMatrix gpa.toRates 0 1 = 0 ∧
    meanMatrix gpa.toRates 1 0 = 4 ∧ meanMatrix gpa.toRates 1 1 = -2 := by
  norm_num [meanMatrix, Matrix.diagonal_apply, production, daughter, removal,
    gpa, TwoType.toRates, Fin.sum_univ_two]

-- The committed compartment is reachable from the renewing compartment, but not conversely.
example : cellEdge gpa.toRates 0 1 ∧ ¬ cellEdge gpa.toRates 1 0 := by
  norm_num [cellEdge, production, daughter, gpa, TwoType.toRates, Fin.sum_univ_two]

-- Reachability in just one direction does not put the committed type in the renewing SCC.
example : (0 : Fin 2) ∈ component gpa.toRates 0 ∧ (1 : Fin 2) ∉ component gpa.toRates 0 := by
  refine ⟨⟨.refl, .refl⟩, fun h => ?_⟩
  rcases h.2.cases_head with h | ⟨k, hk, _⟩
  · exact (by decide : (1 : Fin 2) ≠ 0) h
  · fin_cases k <;>
      norm_num [cellEdge, production, daughter, gpa, TwoType.toRates, Fin.sum_univ_two] at hk

example : IsGPA gpa.toRates ({0} : Set (Fin 2)) := by
  refine ⟨0, rfl, 0, 0, ?_, Or.inl ⟨rfl, rfl⟩⟩
  norm_num [gpa, TwoType.toRates]

example : IsGIA (giaModel 2 (1 / 2)).toRates ({0} : Set (Fin 2)) := by
  intro i hi j k hp
  obtain rfl := hi
  fin_cases j <;> fin_cases k <;> norm_num [giaModel, TwoType.toRates] at hp
  norm_num

-- Birth and loss of renewing cells both have rate one per cell in this balanced fixture.
example : pgfField gpa.toRates ![(1 / 2 : ℝ), 1] 0 = 1 / 4 ∧
    pgfField gpa.toRates ![(1 / 2 : ℝ), 1] 1 = 0 := by
  norm_num [pgfField, gpa, TwoType.toRates, Fin.sum_univ_two]

-- Boundary and first internal equation of the committed master equation.
example : giaForward 5 2 (fun n => (n : ℝ) + 1) 0 = -3 ∧
    giaForward 5 2 (fun n => (n : ℝ) + 1) 1 = -5 := by
  norm_num [giaForward]

-- With p=q=1/2 the committed law is geometric with one half its mass at zero.
example : (giaLaw (1 / 2) (1 / 2)).real {0} = 1 / 2 := by
  rw [giaLaw_mass (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_one, Real.Gamma_one]

-- At mean one, x=1 is the rescaled grid point corresponding to count one, of mass 1/4.
example : giaInterpolation (1 / 2) (1 / 2) 1 = 1 / 4 := by
  have h : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one,
      one_mul]
  norm_num [giaInterpolation, giaMean, Real.rpow_one, Real.Gamma_one, h]

-- With Poisson mean one, both thresholds select only the empty committed compartment.
example : giaScaledCDF 1 0 0 = Real.exp (-1) ∧ giaCenteredCDF 1 0 (-1) = Real.exp (-1) := by
  have hScaled : {k : ℕ | (k : ℝ) / giaMean 1 0 ≤ 0} = {0} := by
    ext k
    simp [giaMean]
  have hCentered : {k : ℕ | Real.sqrt 1 * ((k : ℝ) / giaMean 1 0 - 1) ≤ -1} = {0} := by
    ext k
    simp [giaMean]
  simp only [giaScaledCDF, giaCenteredCDF, hScaled, hCentered, giaLaw, ite_true,
    ProbabilityTheory.poissonMeasure_real_singleton]
  norm_num

-- Finite-time survival conditioning gives a geometric positive-count law, not a density.
example : transitionProb 1 1 3 1 2 / (1 - transitionProb 1 1 3 1 0) = 3 / 16 := by
  simpa using (critical_conditional_mass 1 3 (by norm_num) (by norm_num) 1)
    |>.trans (by norm_num)

-- A half-empty cohort has unconditional mean one, but the surviving clone has size two.
private noncomputable def cohort : Measure (Fin 2 → ℕ) :=
  (1 / 2 : ENNReal) • Measure.dirac (0 : Fin 2 → ℕ) + (1 / 2 : ENNReal) • Measure.dirac ![1, 1]

private theorem totalFixture : totalCount (![1, 1] : Fin 2 → ℕ) = 2 := by
  norm_num [totalCount, Fin.sum_univ_two]

private theorem totalZero : totalCount (0 : Fin 2 → ℕ) = 0 := by simp [totalCount]

private theorem cohort_integral : (∫ y, (totalCount y : ℝ) ∂cohort) = 1 := by
  have hi (y : Fin 2 → ℕ) : Integrable (fun x => (totalCount x : ℝ))
      ((1 / 2 : ENNReal) • Measure.dirac y) :=
    (integrable_dirac (by finiteness)).smul_measure (by simp)
  unfold cohort
  rw [integral_add_measure (hi 0) (hi ![1, 1]), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, totalZero, totalFixture]
  norm_num [ENNReal.toReal_div]

open Classical in
private theorem cohort_mass (s : Set (Fin 2 → ℕ)) (h₀ : (0 : Fin 2 → ℕ) ∉ s) :
    cohort.real s = if (![1, 1] : Fin 2 → ℕ) ∈ s then 1 / 2 else 0 := by
  classical
  have hm : MeasurableSet s := .of_discrete
  unfold cohort
  rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hm,
    Measure.dirac_apply' _ hm]
  by_cases h₁ : (![1, 1] : Fin 2 → ℕ) ∈ s <;>
    simp [Set.indicator, h₀, h₁]

private theorem cohort_mean : survivingMean cohort = 2 := by
  unfold survivingMean
  rw [cohort_integral, cohort_mass _ (by simp [totalZero])]
  norm_num [totalFixture]

example : survivingMean cohort = 2 := cohort_mean

-- The empty clone contributes no mass, even below the surviving clone's rescaled size.
example : survivingScaledCDF cohort (1 / 2) = 0 ∧ survivingScaledCDF cohort 1 = 1 := by
  unfold survivingScaledCDF
  simp_rw [cohort_mean]
  have hden : cohort.real {y | 0 < totalCount y} = 1 / 2 := by
    rw [cohort_mass _ (by simp [totalZero])]
    norm_num [totalFixture]
  rw [hden, cohort_mass _ (by simp [totalZero]), cohort_mass _ (by simp [totalZero])]
  norm_num [totalFixture]
