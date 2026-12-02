/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Spherical.SphericalArm

@[expose] public section

/-!
# Cauchy's spherical arm lemma

The general polygon comparison is recorded here as a statement. The convex polygon
hypothesis and the comparison for three vertices are in `SphericalArm`.
-/

open InnerProductGeometry

namespace MetaMathlibExt.SphericalArm

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Point" => Metric.sphere (0 : E) 1
local notation "arc" =>
  @Dist.dist Point (@PseudoMetricSpace.toDist Point
    (@MetricSpace.toPseudoMetricSpace Point (sphereAngleMetricSpace E)))

/-- **Spherical arm lemma.** Let `x` and `y` be convex spherical polygons, each contained in an
open hemisphere, with `n + 3` cyclically ordered vertices. Consecutive vertices may lie on a
common great circle, allowing an interior angle of `π`. Suppose their successive sides have
pairwise equal angular lengths, excluding the closing side, and each interior angle along the arm
of `x` is at most its counterpart in `y`. Then the angular distance from the first to the last
vertex of `x` is at most the corresponding distance in `y`. These distances are equal exactly
when all the compared angles are equal.

Source: I. Pak, *Lectures on Discrete and Polyhedral Geometry*,
<https://www.math.ucla.edu/~pak/geompol8.pdf>, Lemma 22.3 and §22.5.
The last distance in the printed conclusion is a misprint; the proof in
§22.5 compares the two endpoint distances. Pak §22.8 attributes the lemma to Legendre, its use
in the rigidity proof to Cauchy, and the correction to Steinitz. The proof in §22.5 is due to
I. J. Schoenberg and S. C. Zaremba, *On Cauchy's lemma concerning convex polygons*,
Canad. J. Math. 19 (1967), 1062–1071. -/
theorem_wanted spherical_arm_comparison {n : ℕ} (x y : Fin (n + 3) → Point)
    (hx : IsConvexSphericalPolygon x) (hy : IsConvexSphericalPolygon y)
    (hs : ∀ i : Fin (n + 2), arc (x i.castSucc) (x i.succ) = arc (y i.castSucc) (y i.succ))
    (ha : ∀ i : Fin (n + 1),
      sphericalAngle (x i.succ.castSucc) (x i.castSucc.castSucc) (x i.succ.succ) ≤
        sphericalAngle (y i.succ.castSucc) (y i.castSucc.castSucc) (y i.succ.succ)) :
    arc (x 0) (x (Fin.last (n + 2))) ≤ arc (y 0) (y (Fin.last (n + 2))) ∧
    (arc (x 0) (x (Fin.last (n + 2))) = arc (y 0) (y (Fin.last (n + 2))) ↔
      ∀ i : Fin (n + 1),
        sphericalAngle (x i.succ.castSucc) (x i.castSucc.castSucc) (x i.succ.succ) =
          sphericalAngle (y i.succ.castSucc) (y i.castSucc.castSucc) (y i.succ.succ))

end MetaMathlibExt.SphericalArm

end
