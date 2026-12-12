/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Geometry.Euclidean.MongePoint
import Mathlib.Geometry.Euclidean.NinePointCircle
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import MathlibExt.Geometry.Euclidean.SimsonWallace

namespace Affine.Triangle

/-- **The Simson line bisects the segment to the orthocenter.** Let `t` be a nondegenerate
triangle with vertices `A = t.points 0`, `B = t.points 1`, `C = t.points 2` in a
two-dimensional real Euclidean affine space, with circumcircle `Γ = t.circumsphere` and
orthocenter `H = t.orthocenter`. For every point `P = p` of `Γ`, with `X`, `Y`, `Z` the
orthogonal projections of `P` to the side lines `BC`, `CA`, `AB`, the four points `X`, `Y`,
`Z` and the midpoint `M = (P + H) / 2` of the segment `PH` are collinear — they lie on the
Simson line of `P` — and `M` lies on the nine-point circle `t.ninePointCircle` of `t`.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §327, p. 207,
https://archive.org/details/bwb_P9-AFM-481; Paul Yiu, *Introduction to the Geometry of the
Triangle* (version 13.0411, April 2013), §5.3, Exercise 2, p. 67,
https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf;
Wikipedia, *Simson line*, revision 1371079326, section on properties,
https://en.wikipedia.org/w/index.php?title=Simson_line&oldid=1371079326. -/
theorem_wanted simson_line_bisects_segment_to_orthocenter {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (_hdim : Module.finrank ℝ V = 2) (t : Affine.Triangle ℝ P) (p : P)
    (hp : p ∈ t.circumsphere) :
    Collinear ℝ ({((t.faceOpposite 0).orthogonalProjectionSpan p : P),
      ((t.faceOpposite 1).orthogonalProjectionSpan p : P),
      ((t.faceOpposite 2).orthogonalProjectionSpan p : P),
      midpoint ℝ p t.orthocenter} : Set P) ∧
    midpoint ℝ p t.orthocenter ∈ t.ninePointCircle

end Affine.Triangle
