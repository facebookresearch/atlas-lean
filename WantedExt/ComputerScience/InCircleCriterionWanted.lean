/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! # In-circle criterion for illegal edges -/

public section

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

/-- The smallest of the three unoriented interior angles of a triangle. -/
noncomputable def triangleMinAngle (a b c : Plane) : ℝ :=
  min (∠ b a c) (min (∠ a b c) (∠ a c b))

/-- **The in-circle criterion for illegal edges.** The triangles `pᵢ pⱼ pₖ` and
`pᵢ pⱼ pₗ` share the diagonal `pᵢ pⱼ` of the convex quadrilateral with boundary order
`pᵢ, pₖ, pⱼ, pₗ`. Convexity and nondegeneracy are expressed by the open diagonals
intersecting and `pᵢ, pⱼ, pₖ` being noncollinear; together these ensure a strictly convex
quadrilateral. The four vertices are not concyclic. The circle through the three
noncollinear vertices is their circumcircle.

Flipping replaces `pᵢ pⱼ` by `pₖ pₗ`, giving triangles `pᵢ pₖ pₗ` and `pⱼ pₖ pₗ`.
The edge is illegal, meaning that the minimum of all six angles strictly increases,
if and only if `pₗ` is strictly inside the circumcircle. This local statement applies
to the two triangles incident to an interior edge of a triangulation.

Sources: Utrecht University, *Geometric Algorithms* (2023), “Delaunay triangulations”,
[the illegal-edge lemma](https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides9.pdf);
D. M. Mount, *CMSC 754: Computational Geometry* (Spring 2020), Lecture 12,
[“Maximizing Angles and Edge Flipping”](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf). -/
theorem_wanted illegalEdge_iff_insideCircumcircle (pᵢ pⱼ pₖ pₗ : Plane)
    (h_noncollinear : ¬ Collinear ℝ ({pᵢ, pⱼ, pₖ} : Set Plane))
    (h_diagonals : (openSegment ℝ pᵢ pⱼ ∩ openSegment ℝ pₖ pₗ).Nonempty)
    (h_not_concyclic : ¬ EuclideanGeometry.Concyclic ({pᵢ, pⱼ, pₖ, pₗ} : Set Plane))
    (circle : EuclideanGeometry.Sphere Plane)
    (hᵢ : pᵢ ∈ circle) (hⱼ : pⱼ ∈ circle) (hₖ : pₖ ∈ circle) :
    min (triangleMinAngle pᵢ pⱼ pₖ) (triangleMinAngle pᵢ pⱼ pₗ) <
        min (triangleMinAngle pᵢ pₖ pₗ) (triangleMinAngle pⱼ pₖ pₗ) ↔
      dist pₗ circle.center < circle.radius

end Cslib.Algorithms.Lean.Geometry
