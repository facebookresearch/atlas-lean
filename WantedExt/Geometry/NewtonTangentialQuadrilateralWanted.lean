/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Euclidean.PitotTheorem
public import MathlibExt.Geometry.Euclidean.AnneTheorem
public import Mathlib.Analysis.Convex.Between
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Newton's theorem for tangential quadrilaterals

The incenter of a tangential quadrilateral lies on its Newton line, the line through the
midpoints of the diagonals.
-/

@[expose] public section

namespace MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted

open EuclideanGeometry EuclideanGeometry.Sphere

/-- **Newton's theorem for tangential quadrilaterals.** Let `ABCD` be a convex quadrilateral of
the Euclidean plane, with diagonals `AC` and `BD` meeting in a point `X` strictly between the
endpoints of each. If `ABCD` has an inscribed circle with center `I` (a positive-radius sphere
tangent to each side line at a point of the closed side), then `I` and the diagonal midpoints
`M` of `AC` and `N` of `BD` are collinear; when the midpoints are distinct — the
non-parallelogram case, since a tangential parallelogram is a rhombus with incenter `M = N` —
`I` lies on the line `MN`. The proof combines Pitot's theorem (equal opposite side sums) with
Anne's theorem applied to the incenter.

Sources: *Tangential quadrilateral*, Wikipedia, sections "Incenter" and "Collinear points"
(<https://en.wikipedia.org/wiki/Tangential_quadrilateral>); *Newton line*, Wikipedia, section
"Properties" (<https://en.wikipedia.org/wiki/Newton_line>); N. Dergiades and D. M. Christodoulou,
*The two incenters of an arbitrary convex quadrilateral*, Forum Geometricorum 17 (2017) 245–254,
Theorem 3; P. Yiu, *Euclidean Geometry*, Section 10.3, Exercise 5
(<https://web.archive.org/web/20161231155719/http://math.fau.edu/Yiu/EuclideanGeometryNotes.pdf>). -/
theorem_wanted newton_tangential_quadrilateral
    {A B C D X I : EuclideanSpace ℝ (Fin 2)}
    (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hI : ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
      s.IsQuadrilateralIncircle A B C D ∧ s.center = I) :
    let M := midpoint ℝ A C
    let N := midpoint ℝ B D
    Collinear ℝ ({I, M, N} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (M ≠ N → I ∈ affineSpan ℝ ({M, N} : Set (EuclideanSpace ℝ (Fin 2))))

end MathlibExt.Geometry.NewtonTangentialQuadrilateralWanted
