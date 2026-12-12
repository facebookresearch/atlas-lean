/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.LyapunovHittingBound

open MeasureTheory Set
open scoped NNReal

-- A constant path on the barrier attains the estimate, including the time-zero hit.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    2 * μ.real {_ω : Ω | ∃ _t : ℝ≥0, (2 : ℝ) ∈ ({2} : Set ℝ)} ≤ 2 := by
  apply mul_measureReal_ever_hits_le_of_stopped_majorant
    (X := fun _ _ => (2 : ℝ)) (V := id) (Y := fun _ _ => (2 : ℝ))
    (ae_of_all _ fun _ => continuous_const) isClosed_singleton (by norm_num)
  · rintro x rfl
    exact le_rfl
  · exact fun _ => integrable_const _
  · exact fun _ => ae_of_all _ fun _ => by norm_num
  · exact fun _ _ => le_rfl
  · simp
