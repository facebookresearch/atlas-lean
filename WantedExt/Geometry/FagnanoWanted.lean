/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
import Mathlib.Analysis.Convex.Between
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Simplex
import MathlibExt.Geometry.Euclidean.OrthicTriangle

open EuclideanGeometry

namespace Affine.Triangle

/-- **Fagnano's problem.** In a two-dimensional real Euclidean affine space, among all
triangles inscribed in an acute triangle, with one vertex on each closed side, the orthic
triangle has the least perimeter: with `A`, `B`, `C` the vertices `t.points 0 1 2`, `D`,
`E`, `F` the feet `t.altitudeFoot 0 1 2` of the three altitudes, and `X`, `Y`, `Z`
arbitrary points of the closed segments `BC`, `CA`, `AB`,
`|DE| + |EF| + |FD| ≤ |XY| + |YZ| + |ZX|`.

If instead the angle at `A` is right or obtuse, the degenerate pedal triangle of `A`
with vertices `D`, `A`, `A` has strictly smaller perimeter than every triangle inscribed
with vertices in the open sides `BC`, `CA`, `AB` (the closed sides minus their
endpoints): `2 * |DA| < |XY| + |YZ| + |ZX|`. For a right angle at `A` this degenerate
triangle is the orthic triangle, since then `E = F = A`.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §264, pp. 168–169,
https://archive.org/details/bwb_P9-AFM-481; Kiran S. Kedlaya, *Geometry Unbound*
(version of 17 January 2006), §9.1, p. 71,
https://kskedlaya.org/geometryunbound/gu-060118.pdf; Wikipedia, *Fagnano's problem*,
revision 1369812966,
https://en.wikipedia.org/w/index.php?title=Fagnano%27s_problem&oldid=1369812966. -/
theorem_wanted fagnano_problem {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (_hdim : Module.finrank ℝ V = 2)
    (t : Affine.Triangle ℝ P) :
    (t.AcuteAngled →
      ∀ X ∈ affineSegment ℝ (t.points 1) (t.points 2),
      ∀ Y ∈ affineSegment ℝ (t.points 2) (t.points 0),
      ∀ Z ∈ affineSegment ℝ (t.points 0) (t.points 1),
        dist (t.altitudeFoot 0) (t.altitudeFoot 1) +
          dist (t.altitudeFoot 1) (t.altitudeFoot 2) +
          dist (t.altitudeFoot 2) (t.altitudeFoot 0) ≤
        dist X Y + dist Y Z + dist Z X) ∧
    (Real.pi / 2 ≤ ∠ (t.points 1) (t.points 0) (t.points 2) →
      ∀ X ∈ affineSegment ℝ (t.points 1) (t.points 2) \ {(t.points 1), (t.points 2)},
      ∀ Y ∈ affineSegment ℝ (t.points 2) (t.points 0) \ {(t.points 2), (t.points 0)},
      ∀ Z ∈ affineSegment ℝ (t.points 0) (t.points 1) \ {(t.points 0), (t.points 1)},
        2 * dist (t.altitudeFoot 0) (t.points 0) <
        dist X Y + dist Y Z + dist Z X)

end Affine.Triangle
