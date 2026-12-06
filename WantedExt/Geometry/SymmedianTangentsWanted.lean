/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

namespace WantedExt.Geometry.SymmedianTangentsWanted

open scoped Affine EuclideanGeometry

/-- In a nondegenerate triangle in a two-dimensional real Euclidean affine space, if the angle
at `A` is not right, the circumcircle tangents at `B` and `C` meet at exactly one point `t`,
and the line `At` is the `A`-symmedian. Here `A`, `B`, `C` are vertices `0`, `1`, `2` of `s`.
The internal bisector has direction the sum of the normalized vectors from `A` to `B` and `C`;
the symmedian is the reflection of the median from `A` in this bisector.

Sources: R. A. Johnson, *Modern Geometry* (1929), §§344, 347, pp. 214–215;
P. Yiu, *Introduction to the Geometry of the Triangle* (version 13.0411, 2013), §4.5.1,
pp. 54–55; Wikipedia, *Symmedian*, construction of the symmedian,
https://en.wikipedia.org/w/index.php?title=Symmedian&oldid=1343648368. -/
private theorem_wanted existsUnique_tangentIntersection_symmedian
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (s : Affine.Triangle ℝ P)
    (hangle : ∠ (s.points 1) (s.points 0) (s.points 2) ≠ Real.pi / 2) :
    let A := s.points 0
    let B := s.points 1
    let C := s.points 2
    let bisector : Submodule ℝ V :=
      ℝ ∙ (NormedSpace.normalize (B -ᵥ A : V) + NormedSpace.normalize (C -ᵥ A : V))
    ∃ t : P,
      line[ℝ, A, t] =
        AffineSubspace.mk' A (ℝ ∙ bisector.reflection (midpoint ℝ B C -ᵥ A : V)) ∧
      ∀ p : P, (p ∈ s.circumsphere.orthRadius B ∧ p ∈ s.circumsphere.orthRadius C) ↔ p = t

end WantedExt.Geometry.SymmedianTangentsWanted
