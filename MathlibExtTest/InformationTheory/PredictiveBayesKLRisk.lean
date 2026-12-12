/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PredictiveBayesKLRisk

/-! # Checks for posterior prediction and support-sensitive KL risk -/

namespace InformationTheory.PredictiveBayesTests

open PredictiveBayes MeasureTheory PMF
open scoped ENNReal

-- With no history and a future observation equal to the parameter, prediction recovers the
-- whole prior, including nondegenerate priors.
example (p : PMF Bool) : posteriorPredictive (p.map (fun k ↦ (k, ()))) PMF.pure () = p := by
  ext y
  have h := history_mul_posteriorPredictive (p.map (fun k ↦ (k, ()))) PMF.pure () y
  have hm : (p.map (fun k ↦ (k, ()))).map Prod.snd = PMF.pure () := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  rw [hm] at h
  simpa [PMF.pure_apply, PMF.map_apply, tsum_fintype] using h

private noncomputable abbrev observed := PMF.pure (false, false)

-- The true history is always false. The forecast on the null history may rule out the true
-- next symbol without changing the risk.
example : risk observed (fun k ↦ PMF.pure k) (fun h ↦ PMF.pure h) = 0 := by
  classical
  simp [risk, observed, PMF.pure_apply]

-- The same support error on the positive-mass history has infinite risk, not zero.
example : risk observed (fun k ↦ PMF.pure k) (fun _ ↦ PMF.pure true) = ⊤ := by
  classical
  have hn : ¬ (PMF.pure false).toMeasure ≪ (PMF.pure true).toMeasure := by
    intro hac
    have hz : (PMF.pure true).toMeasure {false} = 0 := by simp [PMF.toMeasure_pure]
    have := hac hz
    simp [PMF.toMeasure_pure] at this
  simp [risk, observed, PMF.pure_apply, klDiv_of_not_ac hn, ENNReal.top_div_of_ne_top]

end InformationTheory.PredictiveBayesTests
