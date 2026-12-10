/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Integration.BoxJordanVolume

open Set MeasureTheory BoxIntegral

-- A single point has null boundary, so a constant extended by zero from it integrates to zero.
example (I : Box (Fin 2)) (x : Fin 2 → ℝ) (hx : x ∈ Box.Icc I) :
    HasIntegral I IntegrationParams.Riemann (({x} : Set (Fin 2 → ℝ)).indicator fun _ ↦ (3 : ℝ))
      BoxAdditiveMap.volume 0 := by
  simpa using hasIntegral_riemann_indicator_of_null_frontier (f := fun _ ↦ (3 : ℝ))
    (singleton_subset_iff.mpr hx) (measure_mono_null frontier_subset_closure (by simp))
    continuousOn_const ⟨3, fun _ _ ↦ by norm_num⟩

-- The empty set has Jordan volume zero in any box.
example (I : Box (Fin 2)) :
    HasIntegral I IntegrationParams.Riemann ((∅ : Set (Fin 2 → ℝ)).indicator fun _ ↦ (1 : ℝ))
      BoxAdditiveMap.volume 0 := by
  simpa using hasIntegral_riemann_indicator_one_volume (I := I) (empty_subset _) (by simp)

-- Two boxes containing the same point give the same integral of the zero extension.
example (I J : Box (Fin 2)) (x : Fin 2 → ℝ) (hI : x ∈ Box.Icc I) (hJ : x ∈ Box.Icc J) :
    integral I IntegrationParams.Riemann (({x} : Set (Fin 2 → ℝ)).indicator fun _ ↦ (3 : ℝ))
        BoxAdditiveMap.volume =
      integral J IntegrationParams.Riemann (({x} : Set (Fin 2 → ℝ)).indicator fun _ ↦ (3 : ℝ))
        BoxAdditiveMap.volume :=
  integral_riemann_indicator_eq_of_null_frontier (singleton_subset_iff.mpr hI)
    (singleton_subset_iff.mpr hJ) (measure_mono_null frontier_subset_closure (by simp))
    continuousOn_const ⟨3, fun _ _ ↦ by norm_num⟩
