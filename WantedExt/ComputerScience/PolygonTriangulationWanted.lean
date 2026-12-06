/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.SegmentVisibilitySharedDefs
public import Mathlib.Analysis.Convex.Topology

/-!
# Diagonals and triangulations of a simple polygon

Sources:
* J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press,
  1987, Chapter 1, §1.3.1.
* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
  Spring 2020, Lecture 33.
-/

@[expose] public section

namespace MathlibExt.Geometry.PolygonTriangulation

open MathlibExt.Geometry.SegmentVisibilityShared

/-- The polygon with vertices $v$ is simple, and $P$ is a compact set with nonempty interior
whose frontier is the union of the polygon's edges. -/
def IsPolygonRegion {n : ℕ} (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) : Prop :=
  IsSimplePolygon v ∧ IsCompact P ∧ (interior P).Nonempty ∧
    frontier P = ⋃ i, edge v i

/-- The closed segment represented by a pair of polygon vertex indices. -/
def chord {n : ℕ} (v : Fin n → ℝ × ℝ) (d : Fin n × Fin n) : Set (ℝ × ℝ) :=
  segment ℝ (v d.1) (v d.2)

/-- Diagonals and triangulations of the polygon with vertices $v$ and region $P$. A diagonal is a
pair of indices $(i, j)$ with $i < j$ and $v_i \ne v_j$ whose open segment lies in the interior
of $P$. A triangulation is a set $D$ of diagonals, inclusion-maximal among families of diagonals
that meet only at common endpoints, together with a finite family $T$ of nondegenerate triangles
with vertices among the $v_i$, whose closed regions cover $P$, whose interiors are pairwise
disjoint, and whose boundaries together are exactly the polygon's sides and the chords of $D$. -/
structure DiagonalAndTriangulationDefinitions {n : ℕ}
    (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) where
  /-- Diagonals are represented once, with the smaller vertex index first. -/
  IsDiagonal : Fin n × Fin n → Prop
  /-- For distinct endpoints, the open segment is the segment's relative interior. -/
  diagonal_iff : ∀ d : Fin n × Fin n,
    IsDiagonal d ↔ d.1 < d.2 ∧ v d.1 ≠ v d.2 ∧
      openSegment ℝ (v d.1) (v d.2) ⊆ interior P
  /-- A diagonal set and a family of nondegenerate triangles form a triangulation. -/
  IsTriangulation :
    Set (Fin n × Fin n) → Set (Affine.Triangle ℝ (ℝ × ℝ)) → Prop
  /-- The subdivision has exactly the polygon boundary and the selected diagonals as its cuts. -/
  triangulation_iff :
    ∀ (D : Set (Fin n × Fin n)) (T : Set (Affine.Triangle ℝ (ℝ × ℝ))),
      IsTriangulation D T ↔
        Maximal (fun E : Set (Fin n × Fin n) =>
          (∀ d ∈ E, IsDiagonal d) ∧
            E.Pairwise (fun d e =>
              chord v d ∩ chord v e ⊆ {v d.1, v d.2} ∩ {v e.1, v e.2})) D ∧
        T.Finite ∧
        (∀ t ∈ T, Set.range t.points ⊆ Set.range v) ∧
        (⋃ t ∈ T, t.closedInterior) = P ∧
        T.Pairwise (fun t u => Disjoint t.interior u.interior) ∧
        (⋃ t ∈ T, frontier t.closedInterior) =
          (⋃ i, edge v i) ∪ ⋃ d ∈ D, chord v d

/-- **Diagonals and triangulations of a simple polygon.** For a simple polygon with at least
three vertices, provide the diagonal and triangulation predicates with the specifications in
`DiagonalAndTriangulationDefinitions`. A diagonal is a closed vertex-to-vertex segment whose
relative interior lies inside the polygon. A triangulation is a finite triangle partition
induced by an inclusion-maximal collection of diagonals meeting only at common endpoints.
Every triangle vertex is a polygon vertex; triangle boundaries may be shared.

The region hypothesis identifies the compact filled polygon by its boundary and nonempty
interior, without requiring a construction of the bounded Jordan region. Ordering the endpoint
indices only chooses one representation for each unoriented diagonal.

Sources: J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987,
Chapter 1, §1.3.1; D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 33. -/
def_wanted diagonalAndTriangulationDefinitions {n : ℕ}
    (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) (_hP : IsPolygonRegion v P) :
    DiagonalAndTriangulationDefinitions v P

end MathlibExt.Geometry.PolygonTriangulation
