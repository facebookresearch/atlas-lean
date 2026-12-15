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

The fixed-effect examples use two individuals and four markers, asymmetric nonzero pseudo-QTN and
tested-marker effects, eligible and ineligible tested markers, p-value substitution across two
other marker fits, a deterministic tie, and missing/empty candidate sets. The random-effect example
uses a genuine two-point probability law with nonzero off-diagonal genetic covariance.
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

private def pseudoQTNs : Finset (Fin 4) := {0}

private def coefficient₂ (q : Fin 4) : ℝ :=
  if q = 0 then 2 else 4

private def coefficient₃ (q : Fin 4) : ℝ :=
  if q = 0 then -1 else 2

/-- The first fit has predictor values `14` and `24`; the pseudo-QTN and tested-marker effects are
both nonzero and asymmetric. -/
example :
    fixedEffectPredictor genotypes pseudoQTNs 2 coefficient₂ 0 = 14 ∧
      fixedEffectPredictor genotypes pseudoQTNs 2 coefficient₂ 1 = 24 := by
  norm_num [fixedEffectPredictor, genotypes, pseudoQTNs, coefficient₂]

private def residual₂ (i : Fin 2) : ℝ :=
  sample.phenotype i - fixedEffectPredictor sample.genotype pseudoQTNs 2 coefficient₂ i

private def residual₃ (i : Fin 2) : ℝ :=
  sample.phenotype i - fixedEffectPredictor sample.genotype pseudoQTNs 3 coefficient₃ i

private noncomputable def coefficientTest₂ (q : ↥(insert (2 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 0 then some ⟨coefficient₂ q.1, 2 / 5, by norm_num⟩
  else some ⟨coefficient₂ q.1, 3 / 5, by norm_num⟩

private noncomputable def coefficientTest₃ (q : ↥(insert (3 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 0 then some ⟨coefficient₃ q.1, 1 / 10, by norm_num⟩
  else some ⟨coefficient₃ q.1, 3 / 10, by norm_num⟩

private noncomputable def fit₂ : FixedEffectFit sample pseudoQTNs 2 where
  tested_not_mem := by decide
  coefficient := coefficient₂
  residual := residual₂
  fitted i := by simp [residual₂]
  coefficientTest := coefficientTest₂
  coefficientTest_estimate q test h := by
    simp only [coefficientTest₂] at h
    split at h <;> cases h <;> rfl

private noncomputable def fit₃ : FixedEffectFit sample pseudoQTNs 3 where
  tested_not_mem := by decide
  coefficient := coefficient₃
  residual := residual₃
  fitted i := by simp [residual₃]
  coefficientTest := coefficientTest₃
  coefficientTest_estimate q test h := by
    simp only [coefficientTest₃] at h
    split at h <;> cases h <;> rfl

private noncomputable def scan : FixedEffectScan sample pseudoQTNs where
  fit j _ := by
    by_cases h₂ : j = 2
    · subst j
      exact some fit₂
    · by_cases h₃ : j = 3
      · subst j
        exact some fit₃
      · exact none

/-- A pseudo QTN has no self-fit, while an outside marker uses its own tested coefficient. -/
example : scan.markerPValue 0 = none ∧ scan.markerPValue 2 = some (3 / 5) := by
  constructor
  · exact scan.markerPValue_eq_none_of_mem (by decide)
  · norm_num [FixedEffectScan.markerPValue, scan, fit₂, coefficientTest₂, pseudoQTNs]

/-- Substitution for pseudo-QTN `0` selects `1/10` from the fit testing marker `3`, not either
fit's tested-marker p-value (`3/5` or `3/10`) and not the larger pseudo-QTN value `2/5`. -/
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

private noncomputable def coefficientTest₃Tie (q : ↥(insert (3 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 0 then some ⟨coefficient₃ q.1, 2 / 5, by norm_num⟩
  else some ⟨coefficient₃ q.1, 3 / 10, by norm_num⟩

private noncomputable def fit₃Tie : FixedEffectFit sample pseudoQTNs 3 where
  tested_not_mem := by decide
  coefficient := coefficient₃
  residual := residual₃
  fitted i := by simp [residual₃]
  coefficientTest := coefficientTest₃Tie
  coefficientTest_estimate q test h := by
    simp only [coefficientTest₃Tie] at h
    split at h <;> cases h <;> rfl

private noncomputable def tieScan : FixedEffectScan sample pseudoQTNs where
  fit j _ := by
    by_cases h₂ : j = 2
    · subst j
      exact some fit₂
    · by_cases h₃ : j = 3
      · subst j
        exact some fit₃Tie
      · exact none

/-- Both eligible fits give the pseudo QTN the same p-value, so the tie deterministically returns
that numeric minimum without choosing a fit. -/
example : tieScan.substitutedPValue 0 (by decide) = some (2 / 5) := by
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
example : emptyScan.substitutedPValue 0 (by decide) = none := by
  rw [emptyScan.substitutedPValue_eq_none_iff]
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨p, hp⟩
  rw [emptyScan.mem_substitutionCandidates_iff] at hp
  obtain ⟨j, hj⟩ := hp
  simp [FixedEffectScan.pseudoQTNPValueAt, emptyScan] at hj

private noncomputable def missingTest₂ (q : ↥(insert (2 : Fin 4) pseudoQTNs)) :
    Option CoefficientTest :=
  if q.1 = 0 then none else coefficientTest₂ q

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

/-- An available marker fit whose pseudo-QTN coefficient test is missing still contributes no
candidate and therefore no substituted p-value. -/
example : missingTestScan.substitutedPValue 0 (by decide) = none := by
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

/-! ### A non-Gaussian random-effect moment witness -/

private noncomputable abbrev coin : Measure Bool :=
  (PMF.uniformFintype Bool).toMeasure

private theorem integral_coin (f : Bool → ℝ) :
    ∫ b, f b ∂coin = (f true + f false) / 2 := by
  change ∫ b, f b ∂(PMF.uniformFintype Bool).toMeasure = _
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformFintype_apply]
  ring

private def amplitude : Fin 2 → ℝ := ![1, 2]

private def geneticEffect (b : Bool) (i : Fin 2) : ℝ :=
  if b then amplitude i else -amplitude i

private def residual (_ : Bool) (_ : Fin 2) : ℝ := 0

private noncomputable def kinshipFrom (_ : Sample (Fin 2) (Fin 4)) (_ : Finset (Fin 4)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => amplitude i * amplitude j / 2

private theorem genetic_mean_zero (i : Fin 2) :
    ∫ b, geneticEffect b i ∂coin = 0 := by
  rw [integral_coin]
  simp [geneticEffect]

private theorem genetic_covariance (i j : Fin 2) :
    cov[fun b => geneticEffect b i, fun b => geneticEffect b j; coin] =
      amplitude i * amplitude j := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [Pi.mul_apply]
  rw [integral_coin, integral_coin, integral_coin]
  simp [geneticEffect]

private theorem residualMoments : ResidualMomentModel coin residual 0 where
  variance_nonneg := le_rfl
  memLp _ := MemLp.of_discrete
  mean_zero _ := by simp [residual]
  variance_eq _ := by
    rw [variance_eq_sub MemLp.of_discrete]
    simp [residual]

private noncomputable def randomModel :
    RandomEffectMomentModel coin sample kinshipFrom pseudoQTNs where
  geneticEffect := geneticEffect
  residual := residual
  geneticVariance := 1
  residualVariance := 0
  geneticVariance_nonneg := zero_le_one
  genetic_memLp _ := MemLp.of_discrete
  genetic_mean_zero := genetic_mean_zero
  genetic_covariance i j := by
    rw [genetic_covariance]
    simp only [kinshipFrom, mul_one]
    ring
  residualMoments := residualMoments

/-- The two-point, non-Gaussian witness has nonzero covariance `Cov(u₀,u₁) = 2`, matching
`2 K₀₁ σₐ²`, and its Equation (4) response at the positive support point is nonzero. -/
example :
    cov[fun b => randomModel.geneticEffect b 0, fun b => randomModel.geneticEffect b 1; coin] = 2 ∧
      randomModel.response true 1 = 2 := by
  constructor
  · change cov[fun b => geneticEffect b 0, fun b => geneticEffect b 1; coin] = 2
    rw [genetic_covariance]
    norm_num [amplitude]
  · norm_num [RandomEffectMomentModel.response, randomModel, geneticEffect, amplitude, residual]

end DomainsTest.Biology.StatisticalGenetics.FarmCPU
