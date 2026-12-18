/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SegmentVisibilitySharedDefs
public import Mathlib.Analysis.Convex.Topology

/-!
# Diagonals and triangulations of a simple polygon

A polygon region is a compact set with nonempty interior whose frontier is the boundary of a
simple polygon. This module defines polygon regions, the closed segments between polygon
vertices, and what diagonal and triangulation predicates must satisfy, and it constructs those
predicates for every polygon region.

## Main definitions

* `IsPolygonRegion v P`: the polygon with vertices `v` is simple, and `P` is a compact set with
  nonempty interior whose frontier is the union of the polygon's edges.
* `chord v d`: the closed segment between the vertices indexed by the pair `d`.
* `DiagonalAndTriangulationDefinitions v P`: a diagonal predicate and a triangulation predicate,
  each specified by a criterion.
* `diagonalAndTriangulationDefinitions`: the diagonal and triangulation predicates of a polygon
  region.

## Implementation notes

The construction defines each predicate by its criterion, so both criteria hold by definition. It
does not use the polygon-region hypothesis, which restricts the construction to the regions that
the two notions are about.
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

/-- Diagonal and triangulation predicates for a vertex list `v` and a region `P`, specified by two
criteria. A pair `(i, j)` of vertex indices is a diagonal exactly when `i < j`, `v i ≠ v j`, and
the open segment from `v i` to `v j` lies in the interior of `P`. A set `D` of index pairs and a
set `T` of nondegenerate triangles form a triangulation exactly when all of the following hold:
`D` is an inclusion-maximal set of diagonals in which any two distinct members meet, if at all,
only in points that are endpoints of both; `T` is finite; every vertex of a triangle in `T` is
one of the points `v i`; the closed triangles in `T` have union `P`; distinct triangles in `T`
have disjoint interiors; and the union of the boundaries of the triangles in `T` equals the union
of the polygon edges `[vᵢ, vᵢ₊₁]` (indices mod `n`) and the closed segments `[vᵢ, vⱼ]` for the
pairs `(i, j)` in `D`. -/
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
def diagonalAndTriangulationDefinitions {n : ℕ}
    (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) (_hP : IsPolygonRegion v P) :
    DiagonalAndTriangulationDefinitions v P where
  IsDiagonal d := d.1 < d.2 ∧ v d.1 ≠ v d.2 ∧ openSegment ℝ (v d.1) (v d.2) ⊆ interior P
  diagonal_iff _ := Iff.rfl
  IsTriangulation D T :=
    Maximal (fun E : Set (Fin n × Fin n) =>
        (∀ d ∈ E, d.1 < d.2 ∧ v d.1 ≠ v d.2 ∧ openSegment ℝ (v d.1) (v d.2) ⊆ interior P) ∧
          E.Pairwise (fun d e =>
            chord v d ∩ chord v e ⊆ {v d.1, v d.2} ∩ {v e.1, v e.2})) D ∧
      T.Finite ∧
      (∀ t ∈ T, Set.range t.points ⊆ Set.range v) ∧
      (⋃ t ∈ T, t.closedInterior) = P ∧
      T.Pairwise (fun t u => Disjoint t.interior u.interior) ∧
      (⋃ t ∈ T, frontier t.closedInterior) = (⋃ i, edge v i) ∪ ⋃ d ∈ D, chord v d
  triangulation_iff _ _ := Iff.rfl

end MathlibExt.Geometry.PolygonTriangulation
