/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

open scoped Affine

namespace MathlibExt.Geometry.SymmedianPointSideDistancesWanted

/-- In a nondegenerate triangle in a two-dimensional real Euclidean affine space, there is
exactly one interior point whose distances to the whole side lines, divided by the respective
opposite side lengths, are equal. It lies on all three symmedians and has trilinear coordinates
`a : b : c`. Each symmedian is the reflection of the median in the internal angle bisector,
whose direction is the sum of the unit side vectors at that vertex.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §342, p. 214,
https://archive.org/details/bwb_P9-AFM-481; Wikipedia, *Lemoine point*, construction section,
https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495. -/
public theorem_wanted symmedian_point_side_distances
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let triangle : Affine.Triangle ℝ P := ⟨![A, B, C], hABC⟩
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let sideDistance : P → P → P → ℝ := fun X Y Z ↦
      Metric.infDist X (affineSpan ℝ ({Y, Z} : Set P) : Set P)
    let bisector : P → P → P → Submodule ℝ V := fun X Y Z ↦
      ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))
    let symmedian : P → P → P → AffineSubspace ℝ P := fun X Y Z ↦
      AffineSubspace.mk' X (ℝ ∙ (bisector X Y Z).reflection (midpoint ℝ Y Z -ᵥ X))
    let ratios : P → Prop := fun X ↦
      sideDistance X B C / a = sideDistance X C A / b ∧
        sideDistance X C A / b = sideDistance X A B / c
    ∃ K : P, K ∈ triangle.interior ∧ ratios K ∧
      (∀ X : P, X ∈ triangle.interior → ratios X → X = K) ∧
      K ∈ symmedian A B C ∧ K ∈ symmedian B C A ∧ K ∈ symmedian C A B ∧
      ∃ t : ℝ, 0 < t ∧ sideDistance K B C = t * a ∧
        sideDistance K C A = t * b ∧ sideDistance K A B = t * c

end MathlibExt.Geometry.SymmedianPointSideDistancesWanted
