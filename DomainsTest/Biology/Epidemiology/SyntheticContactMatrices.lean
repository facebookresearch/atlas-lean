/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SyntheticContactMatrices
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests of the Poisson random-effects contact model

Two participants of age groups `0` and `1`, with activity effects two and three, and
location-specific rates on two age groups witness the model and exercise its Poisson law. The
all-locations and physical-distancing matrices are checked at the ends of `[0, 1]`, a
one-group next-generation matrix gives `R₀ = q u C y`, and the smoothness link is checked
against its logarithmic form.

Source: K. Prem et al., "Projecting contact matrices in 177 geographical regions: an update and
comparison with empirical data for the COVID-19 era", PLoS Computational Biology 17(7) (2021),
e1009098. https://doi.org/10.1371/journal.pcbi.1009098.
-/

public section

namespace DomainsTest.Biology.SyntheticContactMatrices

open Domains.Biology.Epidemiology.SyntheticContactMatrices
open WantedExt.Biology.HierarchicalPoissonContactsWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0 R0_smul_one_of_nonneg)
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

private def rates : ContactLocation → Matrix (Fin 2) (Fin 2) ℝ≥0
  | .home => !![1, 2; 3, 4]
  | .work => !![5, 0; 0, 5]
  | .school => 0
  | .other => 1

/-- Non-vacuity witness: participant `i` is in age group `i`, with activity effects two and
three. -/
private def model : ContactSurveyModel (Fin 2) (Fin 2) where
  age i := i
  activity i := if i = 0 then 2 else 3
  activity_pos i := by
    split <;> norm_num
  rate := rates

private lemma model_mean : model.mean (1, 0, .home) = 9 := by
  simp [ContactSurveyModel.mean, model, rates]
  norm_num

example : IsProbabilityMeasure model.law := inferInstance

example : iIndepFun (fun j (x : Fin 2 × Fin 2 × ContactLocation → ℕ) => x j) model.law :=
  model.iIndepFun_law

example : HasLaw (fun x => x (1, 0, .home)) (poissonMeasure 9) model.law := by
  simpa [model_mean] using model.hasLaw_law (1, 0, .home)

/-- The expected count is the Poisson mean `σ_1 λ^H_{1,0} = 3 · 3`. -/
example : (∫ x, (x (1, 0, .home) : ℝ) ∂model.law) = 9 := by
  refine ((model.hasLaw_law (1, 0, .home)).integral_comp
    measurable_from_nat.aestronglyMeasurable).trans ((integral_natCast_poissonMeasure _).trans ?_)
  rw [model_mean]
  norm_num

/-- A location with zero rates gives counts that are almost surely zero. -/
example : HasLaw (fun x => x (0, 1, .school)) (Measure.dirac 0) model.law := by
  have h : model.mean (0, 1, .school) = 0 := by simp [ContactSurveyModel.mean, model, rates]
  simpa [h, poissonMeasure_zero] using model.hasLaw_law (0, 1, .school)

example : model.contactMatrix .home = !![1, 2; 3, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ContactSurveyModel.contactMatrix, model, rates]

/-- The all-locations matrix is the sum over the four locations. -/
example (C : ContactLocation → Matrix (Fin 2) (Fin 2) ℝ) :
    allLocationsContactMatrix C = ∑ L, C L := by
  rw [show (Finset.univ : Finset ContactLocation) = {.home, .work, .school, .other} from rfl]
  simp [allLocationsContactMatrix, add_assoc]

/-- Without distancing (`f = 0`), the all-locations matrix is unchanged. -/
example (C : ContactLocation → Matrix (Fin 2) (Fin 2) ℝ) :
    distancedContactMatrix 0 C = allLocationsContactMatrix C := by
  simp [distancedContactMatrix, allLocationsContactMatrix, add_assoc]

/-- With full distancing (`f = 1`), only home contacts remain. -/
example (C : ContactLocation → Matrix (Fin 2) (Fin 2) ℝ) :
    distancedContactMatrix 1 C = C .home := by
  simp [distancedContactMatrix]

/-- Halving the contacts outside the household. -/
example : distancedContactMatrix ⟨1 / 2, by norm_num, by norm_num⟩ model.contactMatrix =
    !![(4 : ℝ), 2; 3, 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [distancedContactMatrix, ContactSurveyModel.contactMatrix, model, rates] <;> norm_num

/-- The next-generation matrix is linear in the contact matrix. -/
example (q c : ℝ) (u y : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    nextGenerationMatrix q u y (c • C) = c • nextGenerationMatrix q u y C := by
  simp only [nextGenerationMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

/-- One age group: `R₀ = q u C y = 2 · 3 · 7 · 5`. -/
example :
    basicReproductionNumber 2 (fun _ => 3) (fun _ => 5)
      (Matrix.of fun _ _ => (7 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = 210 := by
  have hK : nextGenerationMatrix 2 (fun _ => 3) (fun _ => 5)
      (Matrix.of fun _ _ => (7 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
        (210 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [nextGenerationMatrix]
    norm_num
  have h := R0_smul_one_of_nonneg (ι := Fin 1) (β := 210) (γ := 1) (by norm_num) one_pos
  rw [one_smul] at h
  rw [basicReproductionNumber, hK, h]
  norm_num

/-- The smoothness link in logarithmic form. -/
example {K : ℕ} (ε : ContactLocation → Fin K × Fin K → ℝ) (L : ContactLocation) (a α : Fin K) :
    Real.log (smoothRates ε L a α : ℝ) =
      (∑ d ∈ ageCellNeighborhood (a, α), ε L d) / (ageCellNeighborhood (a, α)).card := by
  rw [coe_smoothRates, Real.log_exp]

/-- Constant hyperparameters `ε = c` give the constant rate `exp c`. -/
example {K : ℕ} (c : ℝ) (L : ContactLocation) (a α : Fin K) :
    (smoothRates (fun _ _ => c) L a α : ℝ) = Real.exp c := by
  classical
  have hmem : (a, α) ∈ ageCellNeighborhood (a, α) := by simp [ageCellNeighborhood]
  have hcard : ((ageCellNeighborhood (a, α)).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(a, α), hmem⟩))
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Smoothed rates also give a model: every rate is positive. -/
example {K : ℕ} (ε : ContactLocation → Fin K × Fin K → ℝ) (L : ContactLocation) (a α : Fin K) :
    0 < smoothRates ε L a α := by
  rw [← NNReal.coe_pos]
  exact Real.exp_pos _

end DomainsTest.Biology.SyntheticContactMatrices
