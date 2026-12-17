/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.BoxIndicatorIntegral

open BoxIntegral MeasureTheory Set Filter

private abbrev Line := Fin 1 → ℝ
private abbrev B : Box (Fin 1) := ⟨0, 1, fun _ => zero_lt_one⟩

-- The lower corner may be used as a tag even though it is outside the half-open volume box.
-- The unit spike there has tagged integral zero, not one.
example : HasIntegral B IntegrationParams.Riemann (({0} : Set Line).indicator (fun _ => (1 : ℝ)))
    BoxAdditiveMap.volume 0 := by
  have h := hasIntegral_indicator_of_aeContinuous (f := fun _ : Line => (1 : ℝ))
    (K := {0}) (I := B) (measurableSet_singleton _) (singleton_subset_iff.mpr B.lower_mem_Icc)
    ⟨1, fun _ _ => by norm_num⟩ (by
      filter_upwards [volume.ae_ne (0 : Line)] with x hx
      apply continuousOn_const.continuousAt_indicator
      exact fun hf => hx (show x ∈ ({0} : Set Line) from
        isClosed_singleton.frontier_subset hf))
  simpa using h
