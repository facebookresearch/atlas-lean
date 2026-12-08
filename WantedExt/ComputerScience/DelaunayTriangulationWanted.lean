/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Lex
public import WantedExt.ComputerScience.PlanarConvexHullWanted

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

/-- A triangulation of the finite planar point set `P`, in the face-based characterization:
a finite set of triples of points of `P` whose filled triangles are nondegenerate, cover
exactly the convex hull of `P`, and have pairwise disjoint interiors. The subdivision is
edge-to-edge: distinct triangles meet in nothing, a shared vertex or a shared full edge,
and no point of `P` lies in a triangle except at its vertices or on an edge except at its
endpoints, so the segments meet only in common endpoints and contain no other point of
`P`. This is the face set of a maximal planar subdivision with vertex set `P`. -/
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

open Classical in
/-- **Delaunay triangulation of a finite planar point set.** Let `P` be a set of `n ≥ 3`
points in the plane, not all on one line. The page states two definitions, which are the
primary content of this module. A triangulation of `P` (`isTriangulation`) is a maximal
planar subdivision with vertex set `P`: a finite set of triples of points of `P` whose
filled nondegenerate triangles cover exactly the convex hull of `P` with pairwise
disjoint interiors, meeting edge-to-edge so that segments meet only in common endpoints
and contain no other point of `P`. A triangulation is Delaunay (`isDelaunay`) when every
one of its triangles has an empty circumcircle: no point of `P` lies in the interior of
the circle through its three vertices.

The existence claim below is an added non-vacuity companion, not stated on the page:
under general position — no three points collinear (`hgen3`) and no four cocircular
(`hgen4`) — a Delaunay triangulation of `P` exists. The cited sources give existence
only under this general-position assumption, via the Voronoi dual. Finiteness is the
`List`/`Finset` cardinality setup shared with the convex-hull prerequisite, and
nondegeneracy is nonzero signed area (`planarTurn`).

Sources: Geometric Algorithms, Utrecht University, 2023, "Delaunay triangulations",
https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides9.pdf, slide 22, the
empty circle property characterizing Delaunay triangulations; D. M. Mount, CMSC 754:
Computational Geometry, Spring 2020, Lecture 12,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf, the
circumcircle property. -/
theorem_wanted delaunayTriangulation (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n)
    (hncol : ¬ Collinear ℝ (↑pts.toFinset : Set (ℝ × ℝ)))
    (hgen3 : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (hgen4 : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      ∀ d ∈ pts.toFinset, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ cocircular a b c d) :
    let P := pts.toFinset
    ∃ tris : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      isTriangulation P tris ∧ isDelaunay P tris

end Cslib.Algorithms.Lean.Geometry
