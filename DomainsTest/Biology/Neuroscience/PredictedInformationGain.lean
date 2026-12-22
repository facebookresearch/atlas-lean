/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PredictedInformationGain

/-! # Binary transition examples -/

open MeasureTheory InformationTheory
open WantedExt.Biology.BayesianMissingInformationWanted
open WantedExt.Biology.PredictedInformationGainWanted
open scoped ENNReal NNReal

private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj, add_halves])

-- Only the row at `false` is unknown; one observation reveals which deterministic row it is.
private noncomputable def model (ω : Bool) (_ : Unit) (r : Bool) : PMF Bool :=
  if r then PMF.pure true else PMF.pure ω

private noncomputable def estimate (_ : Unit) (r : Bool) : PMF Bool :=
  if r then PMF.pure true else coin

private theorem fair_surprisal (t : Bool) : surprisal (coin t) = 1 := by
  have h : coin t = (2 : ℝ≥0∞)⁻¹ := by simp [coin]
  rw [h, surprisal_of_ne_zero (by simp), ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.logb,
    Real.log_inv, neg_div, neg_neg, div_self (Real.log_pos one_lt_two).ne', ENNReal.ofReal_one]

private theorem cost_before (ω : Bool) : missingInformation (model ω) estimate = 1 := by
  classical
  have hone : surprisal 1 = 0 := by simp [surprisal]
  simp [missingInformation, model, estimate, crossEntropy_pure, fair_surprisal, hone]

private theorem cost_after (ω : Bool) : missingInformation (model ω) (model ω) = 0 := by
  classical
  simp [missingInformation, crossEntropy_eq_shannonEntropy_add_klDiv]

-- Summing the actual joint law gives exactly one bit, not the product of independent marginals.
example : predictedInformationGain coin.toMeasure model estimate model () false = 1 := by
  classical
  rw [predictedInformationGain, integral_fintype Integrable.of_finite]
  simp [model, PMF.pure_apply, informationGain, cost_before, cost_after,
    toMeasure_real_singleton, coin, smul_eq_mul]
  norm_num

-- The second row assigns `false` probability zero, so this observation leaves the prior unchanged.
example : posteriorAfterTransition coin.toMeasure model () true false = coin.toMeasure := by
  classical
  simp [posteriorAfterTransition, predictiveNextState, model, PMF.pure_apply]
