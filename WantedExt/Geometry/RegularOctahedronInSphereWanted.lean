/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import WantedExt.Geometry.PlatonicClassificationWanted

@[expose] public section

namespace MathlibExt.Geometry.RegularOctahedronInSphereWanted

open scoped Topology
open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

/-- **Edges of an octahedron.** Two points `x` and `y` of `E 3` form an edge of a convex
polytope `P` when both are vertices of `P`, they are distinct, the segment between them
(the convex hull of `{x, y}`) is an exposed face of `P`, and that segment is one-dimensional.

The dimension is counted affinely: `vectorSpan` spans differences, so by
`affineSpan_convexHull` and `vectorSpan_pair` the span is `ℝ ∙ (x -ᵥ y)`, of rank one for
`x ≠ y`. -/
def IsEdge (P : ConvexPolytope 3) (x y : E 3) : Prop :=
  x ∈ P.vertices ∧ y ∈ P.vertices ∧ x ≠ y ∧
    P.IsFace (convexHull ℝ ({x, y} : Set (E 3))) ∧
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ ({x, y} : Set (E 3)))) = 1

/--
**Inscribing a regular octahedron in a sphere.** In Euclidean three-space, let `S` be the sphere
of diameter `D > 0` with centre `c`. One can construct a regular octahedron whose six vertices are
the endpoints of three mutually perpendicular diameters of `S`: for some orthonormal triple `u`,
the vertices are `c ± (D / 2) • u i`. Its edge length `a` satisfies `D ^ 2 = 2 * a ^ 2`.

Regularity is flag-transitive `ConvexPolytope.IsRegular`; affine dimensions are
`Module.finrank ℝ (vectorSpan ℝ ·)`, zero on singletons since `vectorSpan` spans differences
(cf. `vectorSpan_singleton`).

Source: Euclid, _Elements_, Book XIII, Proposition 14
(https://mathcs.clarku.edu/~djoyce/elements/bookXIII/propXIII14.html), construction and D. E.
Joyce's guide to the three diameters.
-/
public theorem_wanted regular_octahedron_in_sphere (c : E 3) (D : ℝ) (hD : 0 < D) :
    ∃ (P : ConvexPolytope 3) (a : ℝ), 0 < a ∧ P.IsRegular ∧
      P.vertices.card = 6 ∧
      (∃ u : Fin 3 → E 3, Orthonormal ℝ u ∧
        (P.vertices : Set (E 3)) =
          {x | ∃ i : Fin 3, x = c + (D / 2) • u i ∨ x = c - (D / 2) • u i}) ∧
      (P.vertices : Set (E 3)) ⊆ Metric.sphere c (D / 2) ∧
      (∀ x y : E 3, IsEdge P x y → dist x y = a) ∧
      D ^ 2 = 2 * a ^ 2

end MathlibExt.Geometry.RegularOctahedronInSphereWanted
