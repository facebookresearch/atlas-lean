/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.StatisticalGenetics.AssociationTests.LocalAncestryInteractionPower
import MathlibExt.Probability.Statistics.LinearModel.CoefficientT
import MathlibExt.Probability.Statistics.LinearModel.LinearHypothesisF
import Batteries.Tactic.Lint
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Matrix
open Domains.Biology.StatisticalGenetics.LocalAncestryInteraction
open MathlibExt.Probability.Statistics.LinearModel
open MathlibExt.Probability.Statistics.SampleCorrelation

-- The pair counts in the three scans, before rounding them for power calculations.
example : (1000).choose 2 = 499500 ∧ (1000000).choose 2 = 499999500000 ∧
    (20000000).choose 2 = 199999990000000 := by norm_num [Nat.choose_two_right]

-- A second same-direction causal variant need not improve correlation with ancestry.
-- Take independent, balanced genotypes and a local ancestry that tags only the first one.
example :
    let g : ℕ → ℝ := fun i ↦ if i % 4 < 2 then -1 else 1
    let h : ℕ → ℝ := fun i ↦ if i % 2 = 0 then -1 else 1
    let l := fun i ↦ g i + 1
    sampleCorrSq g l 4 = 1 ∧ sampleCorrSq (g + h) l 4 = 1 / 2 := by
  norm_num [sampleCorrSq, sampleMean, Finset.sum_range_succ]

-- The coefficient with an estimated standard error has a finite residual-df denominator.
example {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Matrix (Fin n) (Fin 4) ℝ) (hX : IsUnit (Xᵀ * X)) (hn : 4 < n)
    (β : Fin 4 → ℝ) {ε : Ω → Fin n → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw (fun ω ↦ σ⁻¹ • ε ω) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ coefficientTStatistic X 3 β (X *ᵥ β + ε ω) ^ 2)
      (snedecorFMeasure 1 (n - 4)) P := by
  simp only [coefficientTStatistic_eq_tStatistic]
  have ha : (Pi.single (3 : Fin 4) 1 : Fin 4 → ℝ) ≠ 0 := by
    intro h
    simpa using congrFun h 3
  simpa using hasLaw_tStatistic_sq hX (by simpa using hn) β hσ hε ha

#lint only unusedArguments in
  Domains.Biology.StatisticalGenetics.AssociationTests.LocalAncestryInteractionPower

#print axioms fittedInteraction_wald

#print axioms unlinked_product_moments
#print axioms interactionScore_attenuation
#print axioms causalInteraction_varianceCorrection
#print axioms localAlternative_correlation_limit
#print axioms threeScan_correlation_scores
#print axioms residualProduct_dot_main
#print axioms interactionWald_law_power
#print axioms interactionWald_null
#print axioms oneResidualDf_null_ne_chiSquare
#print axioms rawAncestryProduct_counterexample
#print axioms multilocus_ancestry_covariance
#print axioms positiveEffects_tagging_counterexample
