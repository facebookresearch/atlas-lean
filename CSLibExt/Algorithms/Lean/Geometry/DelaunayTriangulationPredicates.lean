/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Planar triangulation and the Delaunay empty-circle property -/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

/-- A point `p` lies strictly inside the circumcircle of the triangle `a b c`: there is a
circle through `a`, `b` and `c` that contains `p` in its interior. Stated with squared
Euclidean distances so no metric-space structure is needed. -/
def inCircumcircleInterior (a b c p : ℝ × ℝ) : Prop :=
  ∃ o : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
    (o.1 - a.1) ^ 2 + (o.2 - a.2) ^ 2 = r ^ 2 ∧
    (o.1 - b.1) ^ 2 + (o.2 - b.2) ^ 2 = r ^ 2 ∧
    (o.1 - c.1) ^ 2 + (o.2 - c.2) ^ 2 = r ^ 2 ∧
    (o.1 - p.1) ^ 2 + (o.2 - p.2) ^ 2 < r ^ 2

/-- Four points are cocircular: they lie on a common circle of positive radius. Stated
with squared Euclidean distances, in the style of `inCircumcircleInterior`. -/
def cocircular (a b c d : ℝ × ℝ) : Prop :=
  ∃ o : ℝ × ℝ, ∃ r : ℝ, 0 < r ∧
    (o.1 - a.1) ^ 2 + (o.2 - a.2) ^ 2 = r ^ 2 ∧
    (o.1 - b.1) ^ 2 + (o.2 - b.2) ^ 2 = r ^ 2 ∧
    (o.1 - c.1) ^ 2 + (o.2 - c.2) ^ 2 = r ^ 2 ∧
    (o.1 - d.1) ^ 2 + (o.2 - d.2) ^ 2 = r ^ 2

/-- The filled triangle spanned by three points. -/
def filledTriangle (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {a, b, c}

/-- `(u, v)` is an unordered edge of the triangle with vertices `a`, `b` and `c`. -/
def isTriangleEdge (a b c u v : ℝ × ℝ) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨
    (u = c ∧ v = b) ∨ (u = c ∧ v = a) ∨ (u = a ∧ v = c)

/-- A triangulation of a finite planar point set `P` is a finite set of triples whose
vertices belong to `P` and include every point of `P`. Each triple has three distinct
vertices and nonzero signed area. The filled triangles cover exactly the convex hull of
`P` and have pairwise disjoint interiors. Two distinct filled triangles are disjoint or
meet in exactly a common vertex or a full common edge. A point of `P` in a filled
triangle must be one of its vertices; a point of `P` on an edge must be an endpoint. -/
def isTriangulation (P : Finset (ℝ × ℝ))
    (tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  (∀ t ∈ tris, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P) ∧
  (∀ p ∈ P, ∃ t ∈ tris, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ∧
  (∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    planarTurn t.1 t.2.1 t.2.2 ≠ 0) ∧
  (∀ p, p ∈ convexHull ℝ (↑P : Set (ℝ × ℝ)) ↔
    ∃ t ∈ tris, p ∈ filledTriangle t.1 t.2.1 t.2.2) ∧
  (∀ t1 ∈ tris, ∀ t2 ∈ tris, t1 ≠ t2 →
    Disjoint (interior (filledTriangle t1.1 t1.2.1 t1.2.2))
      (interior (filledTriangle t2.1 t2.2.1 t2.2.2))) ∧
  (∀ t ∈ tris, ∀ p ∈ P, p ∈ filledTriangle t.1 t.2.1 t.2.2 →
    p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) ∧
  (∀ t1 ∈ tris, ∀ t2 ∈ tris, t1 ≠ t2 →
    let F1 := filledTriangle t1.1 t1.2.1 t1.2.2
    let F2 := filledTriangle t2.1 t2.2.1 t2.2.2
    Disjoint F1 F2 ∨
      (∃ v, F1 ∩ F2 = {v} ∧
        (v = t1.1 ∨ v = t1.2.1 ∨ v = t1.2.2) ∧
        (v = t2.1 ∨ v = t2.2.1 ∨ v = t2.2.2)) ∨
      (∃ u v, isTriangleEdge t1.1 t1.2.1 t1.2.2 u v ∧
        isTriangleEdge t2.1 t2.2.1 t2.2.2 u v ∧ F1 ∩ F2 = segment ℝ u v)) ∧
  (∀ t ∈ tris, ∀ u v, isTriangleEdge t.1 t.2.1 t.2.2 u v →
    ∀ p ∈ P, p ∈ segment ℝ u v → p = u ∨ p = v)

/-- The Delaunay empty-circle property: for every triangle of the triangulation, no point
of `P` lies in the interior of the circle through its three vertices (its circumcircle). -/
def isDelaunay (P : Finset (ℝ × ℝ))
    (tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∀ t ∈ tris, ∀ p ∈ P, ¬ inCircumcircleInterior t.1 t.2.1 t.2.2 p

end Cslib.Algorithms.Lean.Geometry
