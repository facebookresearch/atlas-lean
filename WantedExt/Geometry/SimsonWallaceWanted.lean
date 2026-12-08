/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Simson–Wallace theorem
-/

@[expose] public section

namespace MathlibExt.Geometry.SimsonWallaceWanted

open AffineSubspace

/-- **Simson–Wallace theorem.** In a two-dimensional real Euclidean affine space, the
orthogonal projections of an arbitrary point onto the complete sidelines of a nondegenerate
triangle are collinear if and only if the point lies on its circumcircle. The feet are never
all equal, and when collinear their affine span is the unique line containing them. At the
first vertex this is its altitude; at its circumcircle antipode this is the opposite sideline.

See R. A. Johnson, *Modern Geometry* (1929), §§192–193, pp. 137–138,
https://archive.org/details/bwb_P9-AFM-481, and K. S. Kedlaya, *Geometry Unbound*
(version of 17 January 2006), Theorem 6.4.1, p. 52,
https://kskedlaya.org/geometryunbound/gu-060118.pdf. -/
theorem_wanted simson_wallace {V : Type*} {P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (hplane : Module.finrank ℝ V = 2) (t : Affine.Triangle ℝ P) (p : P) :
    let feet : Fin 3 → P := fun i => (t.faceOpposite i).orthogonalProjectionSpan p
    let s := affineSpan ℝ (Set.range feet)
    (Collinear ℝ (Set.range feet) ↔ p ∈ t.circumsphere) ∧
      (∃ i j : Fin 3, feet i ≠ feet j) ∧
      (Collinear ℝ (Set.range feet) →
        Module.finrank ℝ s.direction = 1 ∧
          ∀ l : AffineSubspace ℝ P, Module.finrank ℝ l.direction = 1 →
            Set.range feet ⊆ l → l = s) ∧
      (p = t.points 0 → s = t.altitude 0) ∧
      (t.circumsphere.IsDiameter (t.points 0) p →
        s = line[ℝ, t.points 1, t.points 2])

end MathlibExt.Geometry.SimsonWallaceWanted
