/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.AssociationTests.LiabilityThresholdCovariates
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Domains.Biology.LiabilityThresholdScore

/-! # Liability threshold score test with fixed clinical covariates -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (caseInd)
open MathlibExt.Probability.FiniteProbability (sampleMean sxy)
open Domains.Biology.StatisticalGenetics.LiabilityThresholdCovariates

namespace WantedExt.Biology.LiabilityThresholdScoreWanted

/-- For a measurable residual `e` with the standard normal law under a probability measure `P`,
covariate effects `c`, population means `tbar`, covariate values `t` and an affine term `m`, put
`μ = ∑ j, c j * (t j - tbar j) + m` and let `z = caseInd (μ + e) 0` be the case indicator. At every
outcome `ω`, `posteriorResidual μ (z ω)` is the mean of `e` under `P` conditioned on `{z = z ω}`. -/
theorem posteriorResidual_eq_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → ℝ) (hem : Measurable e)
    (he : HasLaw e (gaussianReal 0 1) P) {ι : Type*} [Fintype ι]
    (c tbar t : ι → ℝ) (m : ℝ) :
    let μ := ∑ j, c j * (t j - tbar j) + m
    let z := caseInd (fun ω => μ + e ω) 0
    ∀ ω, posteriorResidual μ (z ω) = ∫ x, e x ∂P[|{x | z x = z ω}] := by
  classical
  dsimp only
  obtain ⟨_, _, _, hcase, hcontrol, _, _⟩ :=
    posterior_mean_residual_liability hem he c tbar t m
  intro ω
  by_cases hz : caseInd (fun x => (∑ j, c j * (t j - tbar j) + m) + e x) 0 ω = 1
  · rw [hz]
    simpa [posteriorResidual] using hcase.symm
  · have hz0 : caseInd (fun x => (∑ j, c j * (t j - tbar j) + m) + e x) 0 ω = 0 := by
      simp only [caseInd, Set.indicator_apply] at hz ⊢
      split_ifs at hz ⊢ <;> simp_all
    rw [hz0]
    simpa [posteriorResidual, neg_div] using hcontrol.symm

end WantedExt.Biology.LiabilityThresholdScoreWanted
