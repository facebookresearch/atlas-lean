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

The general polygon comparison is recorded here as a statement. The distance and
angle model and the comparison for three vertices are in `SphericalArm`.

## References

* I. Pak, *Lectures on Discrete and Polyhedral Geometry*, Lemma 22.3 and §22.5,
  <https://www.math.ucla.edu/~pak/geompol8.pdf>. The last distance in the printed
  conclusion of Lemma 22.3 is a misprint; §22.5 compares the two endpoint distances.
-/

namespace MetaMathlibExt.SphericalArm

/-- **Spherical arm lemma.** Let `x` and `y` be convex spherical polygons, each contained in an
open hemisphere, with `n + 3` cyclically ordered vertices. Suppose their successive sides have
pairwise equal lengths, excluding the closing side, and each interior angle along the arm of `x`
is at most its counterpart in `y`. Then the distance from the first to the last vertex of `x`
is at most the corresponding distance in `y`. These distances are equal exactly when all the
compared angles are equal. -/
public theorem_wanted sphericalArmComparison {n : ℕ} (x y : Fin (n + 3) → Point)
    (hx : IsConvexSphericalPolygon x) (hy : IsConvexSphericalPolygon y)
    (hs : ∀ i : Fin (n + 2), distance (x i.castSucc) (x i.succ) =
      distance (y i.castSucc) (y i.succ))
    (ha : ∀ i : Fin (n + 1),
      interiorAngle (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ) ≤
        interiorAngle (y i.castSucc.castSucc) (y i.succ.castSucc) (y i.succ.succ)) :
    distance (x 0) (x (Fin.last (n + 2))) ≤ distance (y 0) (y (Fin.last (n + 2))) ∧
    (distance (x 0) (x (Fin.last (n + 2))) = distance (y 0) (y (Fin.last (n + 2))) ↔
      ∀ i : Fin (n + 1),
        interiorAngle (x i.castSucc.castSucc) (x i.succ.castSucc) (x i.succ.succ) =
          interiorAngle (y i.castSucc.castSucc) (y i.succ.castSucc) (y i.succ.succ))

end MetaMathlibExt.SphericalArm

end
