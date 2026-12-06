/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Equiv.Fin.Rotate
public import MathlibExt.Geometry.Spherical.SphericalLawOfCosines
public import MathlibExt.Geometry.Spherical.Trigonometry

@[expose] public section

namespace MathlibExt.Geometry.CauchyArmLemmaSphereWanted

open InnerProductGeometry
open scoped RealInnerProductSpace

/-- Distinct unit vectors, in cyclic boundary order, form a convex spherical polygon with
nonempty interior in an open hemisphere. The supporting-great-circle condition says that,
for one choice of orientation, every vertex lies on the same closed side of each directed
edge. The nonzero triple product excludes polygons contained in a great circle; the
non-strict supporting inequalities allow collinear boundary vertices. -/
def IsConvexSphericalPolygon {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧
  Function.Injective x ∧
  (∃ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 ∧ ∀ i, 0 < ⟪c, x i⟫) ∧
  (∃ i j k : Fin n, ⟪x i, EuclideanSpace.cross (x j) (x k)⟫ ≠ 0) ∧
  (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ i j : Fin n, 0 ≤ ε * ⟪EuclideanSpace.cross (x i) (x (finRotate n i)), x j⟫)

/-- **Cauchy's arm lemma on the sphere.** Let two convex spherical polygons with `n ≥ 3`
vertices lie in open hemispheres of the unit sphere in `ℝ³`, with their vertices in cyclic
order. If corresponding links from vertex `0` through vertex `n - 1` have equal great-circle
lengths, and the interior angles at vertices `1, …, n - 2` of the first polygon are at most
those of the second, then the distance between the endpoints of the first arm is at most
that of the second. Equality holds if and only if every compared interior angle is equal.

`angle` is great-circle distance for unit vectors, and `sphericalAngle` takes the vertex of
the interior angle as its first argument. The polygon predicate includes the standard
distinct-vertex and nonempty-interior conditions, permits straight boundary angles, and
allows separate hemispheres and orientations for the two polygons.

Source: I. Pak, *Lectures on Discrete and Polyhedral Geometry*, Lemma 22.3 and §22.5,
https://www.math.ucla.edu/~pak/geompol8.pdf. The primed endpoints are vertices `0` and
`n - 1`, correcting the printed endpoint misprint. Pak states necessity of angle equality;
the converse follows from congruence of arms with equal links and angles. The spherical
law of cosines (`MetaMathlibExt.spherical_law_of_cosines_general`) is the base case. -/
theorem_wanted cauchy_arm_lemma_sphere {n : ℕ} (hn : 3 ≤ n)
    (x x' : Fin n → EuclideanSpace ℝ (Fin 3))
    (hx : IsConvexSphericalPolygon x) (hx' : IsConvexSphericalPolygon x')
    (hlinks : ∀ i : Fin n, i.val + 1 < n →
      angle (x i) (x (finRotate n i)) = angle (x' i) (x' (finRotate n i)))
    (hangles : ∀ i : Fin n, 0 < i.val ∧ i.val + 1 < n →
      sphericalAngle (x i) (x ((finRotate n).symm i)) (x (finRotate n i)) ≤
        sphericalAngle (x' i) (x' ((finRotate n).symm i)) (x' (finRotate n i))) :
    angle (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩) ≤
        angle (x' ⟨0, by omega⟩) (x' ⟨n - 1, by omega⟩) ∧
      (angle (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩) =
          angle (x' ⟨0, by omega⟩) (x' ⟨n - 1, by omega⟩) ↔
        ∀ i : Fin n, 0 < i.val ∧ i.val + 1 < n →
          sphericalAngle (x i) (x ((finRotate n).symm i)) (x (finRotate n i)) =
            sphericalAngle (x' i) (x' ((finRotate n).symm i)) (x' (finRotate n i)))

end MathlibExt.Geometry.CauchyArmLemmaSphereWanted
