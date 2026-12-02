/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Geometry.Manifold.MeasureZero

@[expose] public section

open scoped Manifold ContDiff
open MeasureTheory Measure Manifold

namespace MathlibExtTest.Geometry.Manifold.MeasureZero

/-! In the model space itself, measure zero is Lebesgue-null. -/

/-- A point of the plane has measure zero. -/
example (v : EuclideanSpace ℝ (Fin 2)) : MeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) {v} := by
  rw [measureZero_self_iff]
  exact measure_singleton v

/-- A countable subset of the plane has measure zero, hence dense complement. -/
example (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : s.Countable) :
    Dense sᶜ := by
  have h : MeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) s := by
    have h' := MeasureZero.biUnion (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) hs (s := fun v ↦ {v})
      fun v _ ↦ by
        rw [measureZero_self_iff]
        exact measure_singleton v
    rwa [Set.biUnion_of_singleton] at h'
  exact h.dense_compl

/-- The whole plane does not have measure zero. -/
example :
    ¬ MeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun h ↦ by simpa using h.interior_eq_empty

/-! The choice of chart and of Haar measure does not matter. -/

example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] (s : Set M) :
    MeasureZero (𝓡∂ 2) s ↔ ∀ e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M,
      volume (e.extend (𝓡∂ 2) '' (s ∩ e.source)) = 0 :=
  measureZero_iff_forall_mem_maximalAtlas (by simp) volume

/-! Mini-Sard: the image of a smooth curve in the plane has measure zero. -/

/-- The diagonal line `t ↦ (t, t)` in the plane has measure zero. -/
example : MeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (Set.range fun t : ℝ ↦ t • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))) := by
  refine measureZero_range_of_finrank_lt (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (by simp) ?_
  exact (contDiff_id.smul contDiff_const).contMDiff

/-! Images of sets of measure zero under smooth maps in equal dimension. -/

example {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [SecondCountableTopology M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {F : M → N}
    (hF : ContMDiff (𝓡 3) (𝓡∂ 3) ∞ F) {s : Set M} (hs : MeasureZero (𝓡 3) s) :
    MeasureZero (𝓡∂ 3) (F '' s) :=
  hs.image_of_contMDiff (hF.of_le (by simp))

end MathlibExtTest.Geometry.Manifold.MeasureZero
