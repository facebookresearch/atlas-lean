/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.FarmCPU

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the FarmCPU fixed- and random-effect models

The fixed-effect examples use two individuals, four markers and two pseudo QTNs. Their coefficient
p-value profiles distinguish substitution for either pseudo QTN from a global minimum over all
coefficient tests. The examples also cover eligible and ineligible tested markers, deterministic
ties, and missing/empty candidate sets. Genuine two-point FEM and REM moment models have nonzero
residual variance; the REM has genetic variance two, selected-genotype-derived kinship and nonzero
off-diagonal genetic covariance without a Gaussian or independence assumption.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.FarmCPU

namespace DomainsTest.Biology.StatisticalGenetics.FarmCPU

private def genotypes : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 2, 3, 4;
     2, -1, 5, -2]

private def sample : Sample (Fin 2) (Fin 4) where
  phenotype := ![13, -5]
  genotype := genotypes

private def pseudoQTNs : Finset (Fin 4) := {0, 1}

private def coefficient₂ (q : Fin 4) : ℝ :=
  if q = 0 then 2 else if q = 1 then -3 else 4

private def coefficient₃ (q : Fin 4) : ℝ :=
  if q = 0 then -1 else if q = 1 then 5 else 2

/-- The marker-2 fit has predictor values `8` and `27`; both pseudo-QTN effects and the tested-marker
effect are nonzero and asymmetric. -/
example :
    fixedEffectPredictor genotypes pseudoQTNs 2 coefficient₂ 0 = 8 ∧
      fixedEffectPredictor genotypes pseudoQTNs 2 coefficient₂ 1 = 27 := by
  norm_num [fixedEffectPredictor, genotypes, pseudoQTNs, coefficient₂]

private def residual₂ (i : Fin 2) : ℝ :=
  sample.phenotype i - fixedEffectPredictor sample.genotype pseudoQTNs 2 coefficient₂ i

private def residual₃ (i : Fin 2) : ℝ :=
  sample.phenotype i - fixedEffectPredictor sample.genotype pseudoQTNs 3 coefficient₃ i

/-- In the marker-2 fit, the two pseudo QTNs have p-values `2/5` and `1/5`, while the tested
marker's own p-value `1/100` is strictly smaller than either substitution value. -/
private noncomputable def coefficientTest₂ (q : ↥(insert (2 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 0 then some ⟨coefficient₂ q.1, 2 / 5, by norm_num⟩
  else if q.1 = 1 then some ⟨coefficient₂ q.1, 1 / 5, by norm_num⟩
  else some ⟨coefficient₂ q.1, 1 / 100, by norm_num⟩

/-- In the marker-3 fit, the pseudo-QTN p-values are `1/10` and `3/5`, while the tested marker's
own p-value is `1/20`. -/
private noncomputable def coefficientTest₃ (q : ↥(insert (3 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 0 then some ⟨coefficient₃ q.1, 1 / 10, by norm_num⟩
  else if q.1 = 1 then some ⟨coefficient₃ q.1, 3 / 5, by norm_num⟩
  else some ⟨coefficient₃ q.1, 1 / 20, by norm_num⟩

private noncomputable def fit₂ : FixedEffectFit sample pseudoQTNs 2 where
  tested_not_mem := by decide
  coefficient := coefficient₂
  residual := residual₂
  fitted i := by simp [residual₂]
  coefficientTest := coefficientTest₂
  coefficientTest_estimate q test h := by
    simp only [coefficientTest₂] at h
    split at h
    · cases h
      rfl
    · split at h <;> cases h <;> rfl

private noncomputable def fit₃ : FixedEffectFit sample pseudoQTNs 3 where
  tested_not_mem := by decide
  coefficient := coefficient₃
  residual := residual₃
  fitted i := by simp [residual₃]
  coefficientTest := coefficientTest₃
  coefficientTest_estimate q test h := by
    simp only [coefficientTest₃] at h
    split at h
    · cases h
      rfl
    · split at h <;> cases h <;> rfl

private noncomputable def scan : FixedEffectScan sample pseudoQTNs where
  fit j _ := by
    by_cases h₂ : j = 2
    · subst j
      exact some fit₂
    · by_cases h₃ : j = 3
      · subst j
        exact some fit₃
      · exact none

/-- Pseudo QTN `0` has no self-fit, while eligible marker `2` uses its own `1/100` coefficient test. -/
example : scan.markerPValue 0 = none ∧ scan.markerPValue 2 = some (1 / 100) := by
  constructor
  · exact scan.markerPValue_eq_none_of_mem (by decide)
  · norm_num [FixedEffectScan.markerPValue, scan, fit₂, coefficientTest₂, pseudoQTNs]

/-- Pseudo-QTN `0` substitutes `1/10`, the minimum of its own cross-fit profile `(2/5, 1/10)`. -/
example : scan.substitutedPValue 0 (by decide) = some (1 / 10) := by
  rw [scan.substitutedPValue_eq_some_iff]
  constructor
  · rw [scan.mem_substitutionCandidates_iff]
    exact ⟨3, by norm_num [FixedEffectScan.pseudoQTNPValueAt, scan, fit₃,
      coefficientTest₃, pseudoQTNs]⟩
  · intro r hr
    rw [scan.mem_substitutionCandidates_iff] at hr
    obtain ⟨j, hj⟩ := hr
    by_cases h₂ : j = 2
    · subst j
      norm_num [FixedEffectScan.pseudoQTNPValueAt, scan, fit₂, coefficientTest₂,
        pseudoQTNs] at hj
      subst r
      norm_num
    · by_cases h₃ : j = 3
      · subst j
        norm_num [FixedEffectScan.pseudoQTNPValueAt, scan, fit₃, coefficientTest₃,
          pseudoQTNs] at hj
        subst r
        norm_num
      · simp [FixedEffectScan.pseudoQTNPValueAt, scan, h₂, h₃, pseudoQTNs] at hj

/-- Pseudo-QTN `1` substitutes `1/5`, even though the other pseudo QTN has candidate `1/10` and the
tested-marker p-values `1/100` and `1/20` are both smaller. This distinguishes per-coefficient
substitution from a global minimum over the fit test table. -/
example : scan.substitutedPValue 1 (by decide) = some (1 / 5) := by
  rw [scan.substitutedPValue_eq_some_iff]
  constructor
  · rw [scan.mem_substitutionCandidates_iff]
    exact ⟨2, by norm_num [FixedEffectScan.pseudoQTNPValueAt, scan, fit₂,
      coefficientTest₂, pseudoQTNs]⟩
  · intro r hr
    rw [scan.mem_substitutionCandidates_iff] at hr
    obtain ⟨j, hj⟩ := hr
    by_cases h₂ : j = 2
    · subst j
      norm_num [FixedEffectScan.pseudoQTNPValueAt, scan, fit₂, coefficientTest₂,
        pseudoQTNs] at hj
      subst r
      exact le_rfl
    · by_cases h₃ : j = 3
      · subst j
        norm_num [FixedEffectScan.pseudoQTNPValueAt, scan, fit₃, coefficientTest₃,
          pseudoQTNs] at hj
        subst r
        norm_num
      · simp [FixedEffectScan.pseudoQTNPValueAt, scan, h₂, h₃, pseudoQTNs] at hj

private noncomputable def coefficientTest₃Tie (q : ↥(insert (3 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 0 then some ⟨coefficient₃ q.1, 1 / 10, by norm_num⟩
  else if q.1 = 1 then some ⟨coefficient₃ q.1, 1 / 5, by norm_num⟩
  else some ⟨coefficient₃ q.1, 1 / 20, by norm_num⟩

private noncomputable def fit₃Tie : FixedEffectFit sample pseudoQTNs 3 where
  tested_not_mem := by decide
  coefficient := coefficient₃
  residual := residual₃
  fitted i := by simp [residual₃]
  coefficientTest := coefficientTest₃Tie
  coefficientTest_estimate q test h := by
    simp only [coefficientTest₃Tie] at h
    split at h
    · cases h
      rfl
    · split at h <;> cases h <;> rfl

private noncomputable def tieScan : FixedEffectScan sample pseudoQTNs where
  fit j _ := by
    by_cases h₂ : j = 2
    · subst j
      exact some fit₂
    · by_cases h₃ : j = 3
      · subst j
        exact some fit₃Tie
      · exact none

/-- Both eligible fits give pseudo-QTN `1` p-value `1/5`, so the tie deterministically returns that
numeric minimum even though pseudo-QTN `0` has the smaller candidate `1/10`. -/
example : tieScan.substitutedPValue 1 (by decide) = some (1 / 5) := by
  rw [tieScan.substitutedPValue_eq_some_iff]
  constructor
  · rw [tieScan.mem_substitutionCandidates_iff]
    exact ⟨2, by norm_num [FixedEffectScan.pseudoQTNPValueAt, tieScan, fit₂,
      coefficientTest₂, pseudoQTNs]⟩
  · intro r hr
    rw [tieScan.mem_substitutionCandidates_iff] at hr
    obtain ⟨j, hj⟩ := hr
    by_cases h₂ : j = 2
    · subst j
      norm_num [FixedEffectScan.pseudoQTNPValueAt, tieScan, fit₂, coefficientTest₂,
        pseudoQTNs] at hj
      subst r
      exact le_rfl
    · by_cases h₃ : j = 3
      · subst j
        norm_num [FixedEffectScan.pseudoQTNPValueAt, tieScan, fit₃Tie, coefficientTest₃Tie,
          pseudoQTNs] at hj
        subst r
        exact le_rfl
      · simp [FixedEffectScan.pseudoQTNPValueAt, tieScan, h₂, h₃, pseudoQTNs] at hj

private def emptyScan : FixedEffectScan sample pseudoQTNs where
  fit _ _ := none

/-- With no supplied fits there is no substitution value; no default p-value is fabricated. -/
example : emptyScan.substitutedPValue 1 (by decide) = none := by
  rw [emptyScan.substitutedPValue_eq_none_iff]
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨p, hp⟩
  rw [emptyScan.mem_substitutionCandidates_iff] at hp
  obtain ⟨j, hj⟩ := hp
  simp [FixedEffectScan.pseudoQTNPValueAt, emptyScan] at hj

private noncomputable def missingTest₂ (q : ↥(insert (2 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 1 then none else coefficientTest₂ q

private noncomputable def fit₂Missing : FixedEffectFit sample pseudoQTNs 2 where
  tested_not_mem := by decide
  coefficient := coefficient₂
  residual := residual₂
  fitted i := by simp [residual₂]
  coefficientTest := missingTest₂
  coefficientTest_estimate q test h := by
    simp only [missingTest₂] at h
    split at h
    · simp_all
    · exact fit₂.coefficientTest_estimate q test h

private noncomputable def missingTestScan : FixedEffectScan sample pseudoQTNs where
  fit j _ := by
    by_cases h₂ : j = 2
    · subst j
      exact some fit₂Missing
    · exact none

/-- An available marker fit whose pseudo-QTN-`1` coefficient test is missing still contributes no
candidate and therefore no substituted p-value. -/
example : missingTestScan.substitutedPValue 1 (by decide) = none := by
  rw [missingTestScan.substitutedPValue_eq_none_iff]
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨p, hp⟩
  rw [missingTestScan.mem_substitutionCandidates_iff] at hp
  obtain ⟨j, hj⟩ := hp
  by_cases h₂ : j = 2
  · subst j
    norm_num [FixedEffectScan.pseudoQTNPValueAt, missingTestScan, fit₂Missing,
      missingTest₂, pseudoQTNs] at hj
  · simp [FixedEffectScan.pseudoQTNPValueAt, missingTestScan, h₂] at hj

/-! ### Non-Gaussian fixed- and random-effect moment witnesses -/

private noncomputable abbrev coin : Measure Bool :=
  (PMF.uniformFintype Bool).toMeasure

private theorem integral_coin (f : Bool → ℝ) :
    ∫ b, f b ∂coin = (f true + f false) / 2 := by
  change ∫ b, f b ∂(PMF.uniformFintype Bool).toMeasure = _
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformFintype_apply]
  ring

/-- A dependent residual on the same fair coin as the genetic effect, with mean zero and variance
four. No independence is available or used. -/
private def momentResidual (b : Bool) (_i : Fin 2) : ℝ :=
  if b then 2 else -2

private theorem residual_mean_zero (i : Fin 2) :
    ∫ b, momentResidual b i ∂coin = 0 := by
  rw [integral_coin]
  simp [momentResidual]

private theorem residual_variance_four (i : Fin 2) :
    Var[fun b => momentResidual b i; coin] = 4 := by
  rw [variance_eq_sub MemLp.of_discrete]
  simp only [Pi.pow_apply]
  rw [integral_coin, integral_coin]
  norm_num [momentResidual]

private theorem residualMoments : ResidualMomentModel coin momentResidual 4 where
  variance_nonneg := by norm_num
  memLp _ := MemLp.of_discrete
  mean_zero := residual_mean_zero
  variance_eq := residual_variance_four

private noncomputable def fixedModel :
    FixedEffectMomentModel coin sample pseudoQTNs 2 where
  tested_not_mem := by decide
  coefficient := coefficient₂
  residual := momentResidual
  residualVariance := 4
  residualMoments := residualMoments

/-- The genuine FEM moment model has residual variance four and evaluates Equation (3) independently
at both support points: `8 + 2 = 10` and `8 - 2 = 6` for individual `0`. -/
example :
    fixedModel.residualVariance = 4 ∧ fixedModel.response true 0 = 10 ∧
      fixedModel.response false 0 = 6 := by
  norm_num [FixedEffectMomentModel.response, fixedModel, fixedEffectPredictor, sample, genotypes,
    pseudoQTNs, coefficient₂, momentResidual]

/-- Sum of the selected pseudo-QTN genotype columns for one individual. -/
private def selectedScore (s : Sample (Fin 2) (Fin 4)) (Q : Finset (Fin 4)) (i : Fin 2) : ℝ :=
  ∑ q ∈ Q, s.genotype i q

/-- An unnormalized kinship derived only from the selected pseudo-QTN genotype columns. -/
private def kinshipFrom (s : Sample (Fin 2) (Fin 4)) (Q : Finset (Fin 4)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => selectedScore s Q i * selectedScore s Q j

/-- Genetic effects `±2` times the selected genotype score; their covariance is four times the
selected-score outer product. -/
private def geneticEffect (b : Bool) (i : Fin 2) : ℝ :=
  let a := 2 * selectedScore sample pseudoQTNs i
  if b then a else -a

private theorem genetic_mean_zero (i : Fin 2) :
    ∫ b, geneticEffect b i ∂coin = 0 := by
  rw [integral_coin]
  simp [geneticEffect]

private theorem genetic_covariance (i j : Fin 2) :
    cov[fun b => geneticEffect b i, fun b => geneticEffect b j; coin] =
      4 * selectedScore sample pseudoQTNs i * selectedScore sample pseudoQTNs j := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [Pi.mul_apply]
  rw [integral_coin, integral_coin, integral_coin]
  simp [geneticEffect]
  ring

private noncomputable def randomModel :
    RandomEffectMomentModel coin sample kinshipFrom pseudoQTNs where
  geneticEffect := geneticEffect
  residual := momentResidual
  geneticVariance := 2
  residualVariance := 4
  geneticVariance_nonneg := by norm_num
  genetic_memLp _ := MemLp.of_discrete
  genetic_mean_zero := genetic_mean_zero
  genetic_covariance i j := by
    rw [genetic_covariance]
    simp only [kinshipFrom]
    ring
  residualMoments := residualMoments

/-- Kinship is coupled to the selected genotype columns: the two-pseudo-QTN off-diagonal value is
`3`, the empty-set value is `0`, and selecting only marker `0` gives `2`. -/
example :
    kinshipFrom sample pseudoQTNs 0 1 = 3 ∧
      kinshipFrom sample (∅ : Finset (Fin 4)) 0 1 = 0 ∧
      kinshipFrom sample ({0} : Finset (Fin 4)) 0 1 = 2 := by
  norm_num [kinshipFrom, selectedScore, sample, genotypes, pseudoQTNs]

/-- The non-Gaussian REM witness has genetic variance two, residual variance four and nonzero
off-diagonal covariance `12 = 2 · K₀₁ · 2`; using the same coin makes `u` and `e` dependent.
Its Equation (4) responses for individual `0` are `6 + 2 = 8` and `-6 - 2 = -8`. -/
example :
    randomModel.geneticVariance = 2 ∧ randomModel.residualVariance = 4 ∧
      cov[fun b => randomModel.geneticEffect b 0,
        fun b => randomModel.geneticEffect b 1; coin] = 12 ∧
      randomModel.response true 0 = 8 ∧ randomModel.response false 0 = -8 := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · change cov[fun b => geneticEffect b 0, fun b => geneticEffect b 1; coin] = 12
    rw [genetic_covariance]
    norm_num [selectedScore, sample, genotypes, pseudoQTNs]
  · norm_num [RandomEffectMomentModel.response, randomModel, geneticEffect, selectedScore,
      sample, genotypes, pseudoQTNs, momentResidual]

end DomainsTest.Biology.StatisticalGenetics.FarmCPU
