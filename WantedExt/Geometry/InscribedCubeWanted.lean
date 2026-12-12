/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import WantedExt.Geometry.PlatonicClassificationWanted

namespace MathlibExt.Geometry.InscribedCubeWanted

@[expose] public section

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

/-- **Inscribing a cube in a sphere.** In Euclidean three-space $\mathbb{R}^3$, let $S$ be the
sphere with centre $c$ and diameter $D > 0$. There is a cube whose eight vertices lie on $S$; a
diagonal joining opposite vertices is a diameter of $S$; and the edge length $a$ of the cube
satisfies $D^2 = 3a^2$.

Here a cube is a regular convex polytope in $\mathbb{R}^3$ (`ConvexPolytope.IsRegular`) with eight
vertices; the vertex opposite a vertex $x$ is its reflection $2c - x$ in the centre, and an edge
is a segment $[x, y]$ between two distinct vertices that is a face of the polytope.

Source: Euclid, *Elements*, Book XIII, Proposition 15 (read in D. E. Joyce's online edition): a
cube is constructed and comprehended in a given sphere, and the square on the diameter of the
sphere is three times the square on the side of the cube; in the proof the diagonal of the cube
is a diameter of the sphere. -/
public theorem_wanted exists_cube_inscribed (c : E 3) {D : ℝ} (hD : 0 < D) :
    ∃ P : ConvexPolytope 3, P.IsRegular ∧ P.vertices.card = 8 ∧
      (∀ x ∈ P.vertices, x ∈ Metric.sphere c (D / 2)) ∧
      (∀ x ∈ P.vertices, (2 : ℝ) • c - x ∈ P.vertices ∧ dist x ((2 : ℝ) • c - x) = D) ∧
      ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, x ≠ y → P.IsFace (segment ℝ x y) →
        D ^ 2 = 3 * dist x y ^ 2

end

end MathlibExt.Geometry.InscribedCubeWanted
