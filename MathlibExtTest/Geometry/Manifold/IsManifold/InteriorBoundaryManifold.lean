/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.IsManifold.InteriorBoundaryManifold

@[expose] public section

open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.IsManifold.InteriorBoundaryManifold

open EuclideanHalfSpace

/-! A general model with corners: the interior is a manifold without boundary. -/

example {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold 𝓘(𝕜, E) ∞ (I.interior M) :=
  inferInstance

/-- Manifolds with corners modelled on the quadrant also have a boundaryless interior. -/
example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 2) M]
    [IsManifold (𝓡c 2) ω M] : IsManifold (𝓡 2) ω ((𝓡c 2).interior M) :=
  inferInstance

/-! Induced regularity `0`: with the ambient `C¹` structure assumed by the charts, the interior and
the boundary are `C⁰` manifolds. -/

example {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
    IsManifold 𝓘(𝕜, E) 0 (I.interior M) :=
  inferInstance

example {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) 1 M] : IsManifold (𝓡 n) 0 ((𝓡∂ (n + 1)).boundary M) :=
  inferInstance

/-! A manifold with boundary: its interior and its boundary. -/

section HalfSpaceModel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [SecondCountableTopology M]

example : IsManifold (𝓡 (n + 1)) ∞ ((𝓡∂ (n + 1)).interior M) := inferInstance

example : IsManifold (𝓡 n) ∞ ((𝓡∂ (n + 1)).boundary M) := inferInstance

example : T2Space ((𝓡∂ (n + 1)).boundary M) := inferInstance

example : SecondCountableTopology ((𝓡∂ (n + 1)).interior M) := inferInstance

/-- The chart of the boundary at `x` reads a boundary point in the chart of `M` at `x` and drops
the (zero) first coordinate. -/
example (x y : (𝓡∂ (n + 1)).boundary M) :
    chartAt (EuclideanSpace ℝ (Fin n)) x y =
      WithLp.toLp 2 fun i ↦ (chartAt (EuclideanHalfSpace (n + 1)) (x : M) y).1 i.succ :=
  rfl

/-- Every boundary point is sent by the chart of `M` at `x` to the boundary hyperplane. -/
example (x y : (𝓡∂ (n + 1)).boundary M) (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    extChartAt (𝓡∂ (n + 1)) (x : M) y 0 = 0 :=
  extChartAt_apply_zero_of_isBoundaryPoint hy y.2

end HalfSpaceModel

/-! The closed half-plane itself, and an explicit boundary chart computation. -/

example : IsManifold (𝓡 2) ∞ ((𝓡∂ 2).interior (EuclideanHalfSpace 2)) := inferInstance

example : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := inferInstance

/-- On the half-plane, the boundary chart at a boundary point is the second coordinate. -/
example (x y : (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    chartAt (EuclideanSpace ℝ (Fin 1)) x y 0 = (y : EuclideanHalfSpace 2).1 1 :=
  rfl

/-! The unit interval: its interior is a `1`-manifold and its boundary a `0`-manifold. -/

example : IsManifold (𝓡 1) ∞ ((𝓡∂ 1).interior (Set.Icc (0 : ℝ) 1)) := inferInstance

example : IsManifold (𝓡 0) ∞ ((𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)) := inferInstance

example : CompactSpace ((𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)) :=
  isCompact_iff_compactSpace.mp
    ((𝓡∂ 1).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact

/-- The chart lemmas apply to the boundary of `[0, 1]`. -/
example (x : (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)) :
    (chartAt (EuclideanSpace ℝ (Fin 0)) x).source =
      Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace 1) (x : Set.Icc (0 : ℝ) 1)).source := by
  rw [chartAt_boundary, boundaryChartAt_source]

example (x : (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)) {z : EuclideanSpace ℝ (Fin 0)}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) x).target) :
    (((chartAt (EuclideanSpace ℝ (Fin 0)) x).symm z : (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)) :
      Set.Icc (0 : ℝ) 1) =
      (extChartAt (𝓡∂ 1) (x : Set.Icc (0 : ℝ) 1)).symm (ofBoundaryCoords z) := by
  rw [chartAt_boundary] at hz ⊢
  exact coe_boundaryChartAt_symm hz

/-! Charts of the interior of the half-plane. -/

example (x : (𝓡∂ 2).interior (EuclideanHalfSpace 2)) :
    (chartAt (EuclideanSpace ℝ (Fin 2)) x).target =
      (extChartAt (𝓡∂ 2) (x : EuclideanHalfSpace 2)).target ∩ interior (Set.range (𝓡∂ 2)) := by
  rw [ModelWithCorners.chartAt_interior, ModelWithCorners.interiorChartAt_target]

example (x : (𝓡∂ 2).interior (EuclideanHalfSpace 2)) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).target) :
    (((chartAt (EuclideanSpace ℝ (Fin 2)) x).symm z : (𝓡∂ 2).interior (EuclideanHalfSpace 2)) :
      EuclideanHalfSpace 2) = (extChartAt (𝓡∂ 2) (x : EuclideanHalfSpace 2)).symm z := by
  rw [ModelWithCorners.chartAt_interior] at hz ⊢
  exact ModelWithCorners.coe_interiorChartAt_symm hz

/-! Inserting and forgetting the first coordinate. -/

example (y : EuclideanSpace ℝ (Fin 3)) : boundaryCoords (ofBoundaryCoords y) = y := by simp

example : ofBoundaryCoords (WithLp.toLp 2 ![5, 7] : EuclideanSpace ℝ (Fin 2)) =
    WithLp.toLp 2 ![0, 5, 7] := by
  ext i
  fin_cases i <;> rfl

end MathlibExtTest.Geometry.Manifold.IsManifold.InteriorBoundaryManifold
