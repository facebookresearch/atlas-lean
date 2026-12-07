/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import MathlibExt.Geometry.Euclidean.PascalTheorem

/-! # The incenter bisects the mixtilinear touch chord -/

@[expose] public section

open EuclideanGeometry
open scoped Affine RealInnerProductSpace

namespace WantedExt.Geometry.MixtilinearTouchChordWanted

/-- The incenter bisects the touch chord of the mixtilinear incircle at vertex `0`.
Let `t` be a nondegenerate triangle in a two-dimensional real Euclidean affine space.
A circle of positive radius tangent to the segments from vertex `0` to vertices `1` and `2`
at `X` and `Y`, neither equal to vertex `0`, and internally tangent to the circumcircle,
has `t.incenter` as the midpoint of `XY`. Moreover, `X` and `Y` are the unique intersections
of those side lines with the perpendicular to the vertex–incenter line through the incenter.

Sources: Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411 (2013),
§1.4, p. 12; Yufei Zhao, *Lemmas in Euclidean Geometry* (2007), Lemma 5,
https://yufeizhao.com/olympiad/geolemmas.pdf. -/
theorem_wanted incenter_eq_midpoint_mixtilinear_touch_chord
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [FiniteDimensional ℝ V]
    (hDim : Module.finrank ℝ V = 2) (t : Affine.Triangle ℝ P) (ω : Sphere P) (X Y : P)
    (hRadius : 0 < ω.radius)
    (hXSegment : X ∈ affineSegment ℝ (t.points 0) (t.points 1))
    (hYSegment : Y ∈ affineSegment ℝ (t.points 0) (t.points 2))
    (hXNe : X ≠ t.points 0) (hYNe : Y ≠ t.points 0)
    (hXTangent : ω.IsTangentAt X line[ℝ, t.points 0, t.points 1])
    (hYTangent : ω.IsTangentAt Y line[ℝ, t.points 0, t.points 2])
    (hInternal : ω.IsIntTangent t.circumsphere) :
    t.incenter = midpoint ℝ X Y ∧
      (∀ p : P, (p ∈ line[ℝ, t.points 0, t.points 1] ∧
        ⟪(p -ᵥ t.incenter : V), t.incenter -ᵥ t.points 0⟫ = 0) ↔ p = X) ∧
      (∀ p : P, (p ∈ line[ℝ, t.points 0, t.points 2] ∧
        ⟪(p -ᵥ t.incenter : V), t.incenter -ᵥ t.points 0⟫ = 0) ↔ p = Y)

end WantedExt.Geometry.MixtilinearTouchChordWanted
