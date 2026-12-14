/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ImportanceSamplingExtended

open MeasureTheory ProbabilityTheory ImportanceSampling
open scoped ENNReal

-- A negative value on a null point does not invalidate the almost-everywhere identity.
private def weighted : Bool → ℝ := fun x => if x then 2 else -3

private lemma measurable_weighted : Measurable weighted := by
  unfold weighted
  fun_prop

private lemma integrable_weighted : Integrable weighted (Measure.dirac true) :=
  integrable_dirac (by simp)

example : CDIS.optimalProposal (Measure.dirac true) weighted =ᵐ[Measure.dirac true]
      (fun x => weighted x / ∫ y, weighted y ∂Measure.dirac true) ∧
    evariance (fun x => weighted x / CDIS.optimalProposal (Measure.dirac true) weighted x)
      ((Measure.dirac true).withDensity fun x =>
        ENNReal.ofReal (CDIS.optimalProposal (Measure.dirac true) weighted x)) = 0 := by
  apply optimal_ae_and_zero_variance measurable_weighted integrable_weighted
  · change ∀ᵐ x ∂Measure.dirac true, 0 ≤ weighted x
    rw [ae_dirac_iff ((measurableSet_le measurable_const measurable_weighted))]
    simp [weighted]
  · simp [weighted]

example : CDIS.optimalProposal (Measure.dirac true) weighted false ≠
    weighted false / ∫ y, weighted y ∂Measure.dirac true := by
  norm_num [CDIS.optimalProposal, weighted]
