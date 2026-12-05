/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import MathlibExt.Geometry.Euclidean.DiagonalFlipAngles

/-!
# The in-circle criterion for an illegal triangulation edge

This is the local test for the two triangles incident to an interior edge. The rest of the
triangulation does not affect either its six angles or the circumcircle through three vertices.
-/

public section

namespace EuclideanGeometry

/-- Write `a`, `b`, `c` for the vertices of a nondegenerate triangle in the Euclidean plane.
Suppose that `ab` and `cd` meet in their relative interiors (the diagonals of the convex
quadrilateral in cyclic order `a,c,b,d`), and that `d` is not on the circumcircle of `abc`.
Flipping `ab` to `cd` strictly increases the minimum of the six triangle angles if and only if
`d` lies strictly inside that circumcircle.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 12,
“Maximizing Angles and Edge Flipping”; Utrecht University, *Geometric Algorithms* (2023),
“Delaunay triangulations”, the illegal-edge criterion. -/
public theorem_wanted diagonalMinAngle_lt_flip_iff_inside_circumcircle
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : EuclideanSpace ℝ (Fin 2))
    (hcross : (openSegment ℝ (t.points 0) (t.points 1) ∩ openSegment ℝ (t.points 2) d).Nonempty)
    (hoff : dist d t.circumcenter ≠ t.circumradius) :
    diagonalMinAngle (t.points 0) (t.points 1) (t.points 2) d <
        diagonalMinAngle (t.points 2) d (t.points 0) (t.points 1) ↔
      dist d t.circumcenter < t.circumradius

end EuclideanGeometry
