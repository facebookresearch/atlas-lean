/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Instances.RealProjectiveSpace

@[expose] public section

open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.Instances.RealProjectiveSpace

open Projectivization

/-! The real projective plane `ℙ ℝ (Fin 3 → ℝ)` carries all the expected structure. -/

example : T2Space (ℙ ℝ (Fin 3 → ℝ)) := inferInstance

example : CompactSpace (ℙ ℝ (Fin 3 → ℝ)) := inferInstance

example : SecondCountableTopology (ℙ ℝ (Fin 3 → ℝ)) := inferInstance

noncomputable example : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ℙ ℝ (Fin 3 → ℝ)) := inferInstance

example : IsManifold (𝓡 2) ∞ (ℙ ℝ (Fin 3 → ℝ)) := inferInstance

example : IsManifold (𝓡 2) ω (ℙ ℝ (Fin 3 → ℝ)) := inferInstance

example : IsManifold (𝓡 2) 1 (ℙ ℝ (Fin 3 → ℝ)) := inferInstance

/-- The vector `(2, 4, 6)` is nonzero. -/
private theorem vec_ne_zero : (![2, 4, 6] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

/-- The chart of index `0` sends the line through `(2, 4, 6)` to `(4 / 2, 6 / 2) = (2, 3)`. -/
example : affineChart 0 (mk ℝ ![2, 4, 6] vec_ne_zero) = WithLp.toLp 2 ![2, 3] := by
  rw [affineChart_mk]
  ext k
  fin_cases k <;> norm_num

/-- The chart of index `2` sends the line through `(2, 4, 6)` to `(2 / 6, 4 / 6)`. -/
example : affineChart 2 (mk ℝ ![2, 4, 6] vec_ne_zero) = WithLp.toLp 2 ![1 / 3, 2 / 3] := by
  rw [affineChart_mk]
  ext k
  fin_cases k <;> simp [Fin.succAbove] <;> norm_num

/-- The inverse of the chart of index `1` inserts `1` in the middle. -/
example : (affineChart 1).symm (WithLp.toLp 2 ![5, 7]) =
    mk ℝ ![5, 1, 7] (fun h ↦ by simpa using congrFun h 1) := by
  rw [affineChart_symm_apply]
  congr 1
  ext k
  fin_cases k <;> rfl

/-- The line through `(0, 1, 0)` lies outside the chart of index `0` and inside the chart of
index `1`. -/
example : mk ℝ ![0, 1, 0] (fun h ↦ by simpa using congrFun h 1) ∉ (affineChart 0).source ∧
    mk ℝ ![0, 1, 0] (fun h ↦ by simpa using congrFun h 1) ∈
      (affineChart (n := 2) 1).source := by
  simp

/-- On the plane, the transition map from the chart of index `0` to the one of index `1` is
`(u₀, u₁) ↦ (1 / u₀, u₁ / u₀)` on `{u₀ ≠ 0}`, and it is smooth there. -/
example (u : EuclideanSpace ℝ (Fin 2)) :
    affineChart 1 ((affineChart 0).symm u) = WithLp.toLp 2 ![1 / u 0, u 1 / u 0] := by
  rw [affineChart_affineChart_symm]
  ext k
  fin_cases k
  · simp [Fin.insertNth_zero', Fin.succAbove]
  · simp [Fin.insertNth_zero', Fin.succAbove]
    rfl

example : ContDiffOn ℝ ∞ (affineChart (n := 2) 1 ∘ (affineChart 0).symm)
    ((affineChart 0).symm ≫ₕ affineChart 1).source :=
  contDiffOn_affineChart_affineChart_symm 0 1

/-! The edge case `n = 0`: the projective space of `ℝ¹` is a single point, a `0`-manifold. -/

example : IsManifold (𝓡 0) ∞ (ℙ ℝ (Fin 1 → ℝ)) := inferInstance

example (p : ℙ ℝ (Fin 1 → ℝ)) : p ∈ (affineChart 0).source := by
  rw [mem_affineChart_source]
  simpa [Fin.fin_one_eq_zero (maxAbsCoordIndex p)] using rep_maxAbsCoordIndex_ne_zero p

/-! The chart at a point is an affine chart. -/

example (p : ℙ ℝ (Fin 3 → ℝ)) :
    chartAt (EuclideanSpace ℝ (Fin 2)) p ∈ Set.range (affineChart (n := 2)) :=
  ⟨_, (chartAt_eq_affineChart p).symm⟩

end MathlibExtTest.Geometry.Manifold.Instances.RealProjectiveSpace
