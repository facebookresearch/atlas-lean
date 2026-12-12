/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import WantedExt.Geometry.PlatonicClassificationWanted

namespace MathlibExt.Geometry.InscribedTetrahedronWanted

@[expose] public section

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

/-- **Inscribing a regular tetrahedron in a sphere.** In Euclidean three-space $\mathbb{R}^3$, let
$S$ be the sphere with centre $c$ and diameter $D > 0$. There is a regular tetrahedron whose four
vertices lie on $S$ and whose edge length $a$ satisfies $D^2 = \tfrac{3}{2} a^2$.

Here a regular tetrahedron is a regular convex polytope in $\mathbb{R}^3$
(`ConvexPolytope.IsRegular`) with four vertices, and an edge is a segment $[x, y]$ between two
distinct vertices that is a face of the polytope; the relation $D^2 = \tfrac{3}{2} a^2$ is written
as $2 D^2 = 3 a^2$.

Source: Euclid, *Elements*, Book XIII, Proposition 13 (read in D. E. Joyce's online edition): a
regular pyramid with triangular base is constructed and comprehended in a given sphere, and the
square on the diameter of the sphere is one and a half times the square on its side. -/
public theorem_wanted exists_regularTetrahedron_inscribed (c : E 3) {D : ℝ} (hD : 0 < D) :
    ∃ P : ConvexPolytope 3, P.IsRegular ∧ P.vertices.card = 4 ∧
      (∀ x ∈ P.vertices, x ∈ Metric.sphere c (D / 2)) ∧
      ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, x ≠ y → P.IsFace (segment ℝ x y) →
        2 * D ^ 2 = 3 * dist x y ^ 2

end

end MathlibExt.Geometry.InscribedTetrahedronWanted
