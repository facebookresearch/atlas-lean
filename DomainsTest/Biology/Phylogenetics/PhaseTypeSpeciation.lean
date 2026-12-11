/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.PhaseTypeSpeciation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for phase-type speciation

Positive-rate exponential and two-phase Coxian representations are tested on a
positive three-tip tree. The tests cover waiting-time formulas, counted tips,
measure-based likelihoods, forest multiplication, and two independent survivals.

## Test instances

* `DomainsTest.Biology.PhaseTypeSpeciation.initialOne`
* `DomainsTest.Biology.PhaseTypeSpeciation.generatorOne`
* `DomainsTest.Biology.PhaseTypeSpeciation.threeTips`
* `DomainsTest.Biology.PhaseTypeSpeciation.positive_threeTips`
* `DomainsTest.Biology.PhaseTypeSpeciation.valid_one`
* `DomainsTest.Biology.PhaseTypeSpeciation.initialTwo`
* `DomainsTest.Biology.PhaseTypeSpeciation.generatorTwo`
* `DomainsTest.Biology.PhaseTypeSpeciation.ratesTwo`
* `DomainsTest.Biology.PhaseTypeSpeciation.coxian_two`
* `DomainsTest.Biology.PhaseTypeSpeciation.valid_two`

## References

A. C. Soewongsono, B. R. Holland, M. M. O'Reilly, "The shape of phylogenies under
phase-type distributed times to speciation and extinction", Bulletin of
Mathematical Biology 84(10) (2022) 118,
https://doi.org/10.1007/s11538-022-01072-w, PMCID PMC9474389, Definitions 1-2,
Theorem 1, Section 2.4, Eqs. (14)-(17).
-/

namespace DomainsTest.Biology.PhaseTypeSpeciation

universe u

open WantedExt.Biology.PhaseTypeSpeciationWanted
open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

private def initialOne : Fin 1 → ℝ := fun _ => 1

private def generatorOne : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => -2)

private def threeTips : SpeciationTree :=
  .node 1 (.leaf 2) (.node 3 (.leaf 4) (.leaf 5))

private theorem positive_threeTips : HasPositiveBranches threeTips := by
  norm_num [threeTips, HasPositiveBranches]

private theorem valid_one : IsValidPH initialOne generatorOne := by
  have hS : ∀ z, phaseTypeSurvival initialOne generatorOne z = Real.exp (-2 * z) := by
    intro z
    simp [phaseTypeSurvival, initialOne, generatorOne, ← Matrix.diagonal_smul,
      Matrix.exp_diagonal, ← Real.exp_eq_exp_ℝ, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [IsStochasticVector, initialOne]
  · constructor
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim _ _))
    constructor
    · intro i
      norm_num [generatorOne]
    · intro i
      fin_cases i
      norm_num [generatorOne]
  · norm_num [generatorOne, Matrix.det_diagonal, isUnit_iff_ne_zero]
  · simp_rw [hS]
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)) using 1
    simp [Function.comp_def]

private def initialTwo : Fin 2 → ℝ := ![1, 0]

private def generatorTwo : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 0, -3]

private def ratesTwo : Fin 2 → ℝ := ![2, 3]

private theorem coxian_two : IsCoxian initialTwo generatorTwo ratesTwo (fun _ => 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [initialTwo]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [generatorTwo, ratesTwo]
  · intro i
    fin_cases i <;> norm_num [ratesTwo]
  · intro i hi
    fin_cases i
    · norm_num
    · norm_num at hi

private theorem valid_two : IsValidPH initialTwo generatorTwo := by
  have h := phaseType_branchLength_likelihood.{0} (by norm_num) initialOne generatorOne
    valid_one threeTips positive_threeTips [threeTips] [.leaf 2]
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 2 (by norm_num)
    initialTwo generatorTwo ratesTwo (fun _ => 1 / 2) coxian_two

example : (phaseTypeMeasure initialTwo generatorTwo).real (Set.Iic 1) =
    phaseTypeCDF initialTwo generatorTwo 1 ∧
    (phaseTypeMeasure initialTwo generatorTwo).real (Set.Ioi 2) =
      phaseTypeSurvival initialTwo generatorTwo 2 ∧
    measureDensity (phaseTypeMeasure initialTwo generatorTwo) 3 =
      phaseTypeDensity initialTwo generatorTwo 3 ∧
    (∫ z : ℝ, z ∂(phaseTypeMeasure initialTwo generatorTwo)) =
      phaseTypeMean initialTwo generatorTwo ∧
    IsProbabilityMeasure (phaseTypeMeasure initialTwo generatorTwo) := by
  have h := phaseType_branchLength_likelihood.{0} (by norm_num) initialTwo generatorTwo
    valid_two threeTips positive_threeTips [threeTips] [.leaf 2]
  exact ⟨h.1 1 (by norm_num), h.2.1 2 (by norm_num), h.2.2.1 3 (by norm_num),
    h.2.2.2.1, h.2.2.2.2.1⟩

example : treeLikelihood initialTwo generatorTwo threeTips =
    phaseTypeDensity initialTwo generatorTwo 1 * phaseTypeDensity initialTwo generatorTwo 3 *
      (phaseTypeSurvival initialTwo generatorTwo 2 *
        phaseTypeSurvival initialTwo generatorTwo 4 *
          phaseTypeSurvival initialTwo generatorTwo 5) ∧
    (internalBranches threeTips).length + 1 = (pendantBranches threeTips).length ∧
    treeLikelihoodCountedTips initialTwo generatorTwo threeTips =
      2 * treeLikelihood initialTwo generatorTwo threeTips := by
  have h := phaseType_branchLength_likelihood.{0} (by norm_num) initialTwo generatorTwo
    valid_two threeTips positive_threeTips [threeTips] [.leaf 2]
  refine ⟨?_, h.2.2.2.2.2.2.1, ?_⟩
  · simpa [threeTips, internalBranches, pendantBranches, mul_assoc] using h.2.2.2.2.2.1
  · have hp := h.2.2.2.2.2.2.2.1
    rw [← h.2.2.2.2.2.1] at hp
    simpa [tipPermutationCount, threeTips, pendantBranches] using hp

example : forestLikelihood initialTwo generatorTwo ([threeTips] ++ [.leaf 2]) =
    forestLikelihood initialTwo generatorTwo [threeTips] *
      forestLikelihood initialTwo generatorTwo [.leaf 2] ∧
    treeLikelihoodFromMeasure (phaseTypeMeasure initialTwo generatorTwo) threeTips =
      treeLikelihood initialTwo generatorTwo threeTips ∧
    forestLikelihoodFromMeasure (phaseTypeMeasure initialTwo generatorTwo) [threeTips, .leaf 2] =
      forestLikelihood initialTwo generatorTwo [threeTips, .leaf 2] := by
  have h := phaseType_branchLength_likelihood.{0} (by norm_num) initialTwo generatorTwo
    valid_two threeTips positive_threeTips [threeTips] [.leaf 2]
  refine ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1 _ ?_⟩
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact positive_threeTips
  · norm_num [HasPositiveBranches]

example {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Fin 2 → Ω → ℝ)
    (hW : ∀ j, HasLaw (W j) (phaseTypeMeasure initialTwo generatorTwo) P)
    (hI : iIndepFun W P) :
    P.real {ω | 1 < W 0 ω ∧ 2 < W 1 ω} =
      phaseTypeSurvival initialTwo generatorTwo 1 *
        phaseTypeSurvival initialTwo generatorTwo 2 := by
  have h := phaseType_branchLength_likelihood.{u} (by norm_num) initialTwo generatorTwo
    valid_two threeTips positive_threeTips [threeTips] [.leaf 2]
  have hj := h.2.2.2.2.2.2.2.2.2.2.2.1 P 2 W ![1, 2] hW hI
    (by intro j; fin_cases j <;> norm_num)
  simpa [Fin.forall_fin_two, Fin.prod_univ_two] using hj

example : treeLikelihood initialOne generatorOne threeTips =
    ((internalBranches threeTips).map (fun s => 2 * Real.exp (-2 * s))).prod *
      ((pendantBranches threeTips).map (fun s => Real.exp (-2 * s))).prod := by
  have hC : IsCoxian initialOne generatorOne (fun _ => 2) (fun _ => 1 / 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      norm_num [initialOne]
    · intro i j
      fin_cases i
      fin_cases j
      norm_num [generatorOne]
    · intro i
      norm_num
    · intro i hi
      omega
  have h := phaseType_branchLength_likelihood.{0} (by norm_num) initialOne generatorOne
    valid_one threeTips positive_threeTips [threeTips] [.leaf 2]
  exact (h.2.2.2.2.2.2.2.2.2.2.2.2.2 initialOne generatorOne 2 (fun _ => 1 / 2) hC).2
    threeTips positive_threeTips

example : phaseTypeDensity initialOne generatorOne 1 = 2 * Real.exp (-2 * 1) ∧
    phaseTypeSurvival initialOne generatorOne 2 = Real.exp (-2 * 2) := by
  have hC : IsCoxian initialOne generatorOne (fun _ => 2) (fun _ => 1 / 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      norm_num [initialOne]
    · intro i j
      fin_cases i
      fin_cases j
      norm_num [generatorOne]
    · intro i
      norm_num
    · intro i hi
      omega
  have h := phaseType_branchLength_likelihood.{0} (by norm_num) initialOne generatorOne
    valid_one threeTips positive_threeTips [threeTips] [.leaf 2]
  have he := (h.2.2.2.2.2.2.2.2.2.2.2.2.2 initialOne generatorOne 2 (fun _ => 1 / 2) hC).1
  exact ⟨(he 1 (by norm_num)).1, (he 2 (by norm_num)).2⟩

example : (∫ z : ℝ, z ∂(phaseTypeMeasure initialOne generatorOne)) = 1 / 2 := by
  have h := phaseType_branchLength_likelihood.{0} (by norm_num) initialOne generatorOne
    valid_one threeTips positive_threeTips [threeTips] [.leaf 2]
  simpa [phaseTypeMean, initialOne, generatorOne, Matrix.inv_diagonal, Matrix.mulVec,
    dotProduct] using h.2.2.2.1

end DomainsTest.Biology.PhaseTypeSpeciation
