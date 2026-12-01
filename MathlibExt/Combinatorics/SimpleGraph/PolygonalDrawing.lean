/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Polygonal good drawings and the crossing number of a simple graph

A transparent polygonal model of the plane drawings used for the ordinary
(topological) crossing number: edges are simple polygonal lines, a good drawing
has injective vertex positions, no vertex inside an edge, no interior meeting of
incident edges, at most one transverse crossing per nonincident edge pair and no
triple interior point, and `crossingNumber G` is the least crossing count over
good drawings. This is not the rectilinear crossing number.

Extracted unchanged from the Harary–Hill crossing-number entry of
`OpenConjectures`, which uses it together with the Albertson, pair-crossing,
hypercube (Erdős–Guy) and Zarankiewicz entries.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

open Set SimpleGraph
open scoped BigOperators

noncomputable section

namespace SimpleGraph.PolygonalDrawing

/-- The Euclidean plane, as the source `EuclideanSpace` type from `PiL2`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A polygonal line from `x` to `y`: a positive number of consecutive
straight segments joined at knots, with first knot `x` and last knot `y`. -/
structure PolygonalLine (x y : Plane) where
  /-- The number of straight segments; `count_pos` requires it to be positive. -/
  segmentCount : ℕ
  count_pos : 0 < segmentCount
  /-- The knots, indexed by `0, ..., segmentCount`; segment `i` joins knots `i` and `i + 1`. -/
  knots : Fin (segmentCount + 1) → Plane
  first : knots 0 = x
  last : knots (Fin.last segmentCount) = y

/-- The closed straight segment between two consecutive knots. -/
def PolygonalLine.segmentSet {x y : Plane} (L : PolygonalLine x y)
    (i : Fin L.segmentCount) : Set Plane :=
  segment ℝ (L.knots (Fin.castSucc i)) (L.knots (Fin.succ i))

/-- The union of the closed knot-to-knot segments. -/
def PolygonalLine.carrier {x y : Plane} (L : PolygonalLine x y) : Set Plane :=
  { p | ∃ i : Fin L.segmentCount, p ∈ L.segmentSet i }

/-- A polygonal line is simple when no segment is degenerate and any point
shared by two distinct segments forces consecutive indices meeting exactly
at their common knot; in particular there are no self-intersections. -/
def PolygonalLine.IsSimple {x y : Plane} (L : PolygonalLine x y) : Prop :=
  (∀ i : Fin L.segmentCount,
    L.knots (Fin.castSucc i) ≠ L.knots (Fin.succ i)) ∧
  ∀ (i j : Fin L.segmentCount) (p : Plane),
    p ∈ L.segmentSet i → p ∈ L.segmentSet j → i ≠ j →
      ((i.val + 1 = j.val ∧ p = L.knots (Fin.succ i) ∧
          p = L.knots (Fin.castSucc j)) ∨
        (j.val + 1 = i.val ∧ p = L.knots (Fin.succ j) ∧
          p = L.knots (Fin.castSucc i)))

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

/-- Ordered edges: ordered endpoint pairs `u < v` with `G.Adj u v`. -/
abbrev OrderedEdge (G : SimpleGraph V) :=
  { p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 }

/-- Two ordered edges are incident when they share an endpoint,
spelled out as equality of one of the four endpoint pairs. -/
def EdgesIncident {G : SimpleGraph V} (e f : OrderedEdge G) : Prop :=
  e.val.1 = f.val.1 ∨ e.val.1 = f.val.2 ∨
    e.val.2 = f.val.1 ∨ e.val.2 = f.val.2

/-- A drawing of `G`: vertex positions plus, for every ordered edge,
a polygonal line joining the positions of its two endpoints. -/
structure Drawing (G : SimpleGraph V) where
  /-- The point of the plane at which each graph vertex is placed. -/
  vertexPosition : V → Plane
  /-- For each ordered edge `(u, v)`, a polygonal line from the position of `u` to the position of
  `v`. -/
  edgeLine : (e : OrderedEdge G) →
    PolygonalLine (vertexPosition e.val.1) (vertexPosition e.val.2)

namespace Drawing

variable {G : SimpleGraph V} (D : Drawing G)

/-- The planar point set occupied by the polygonal line of `e`. -/
def edgeCarrier (e : OrderedEdge G) : Set Plane :=
  (D.edgeLine e).carrier

/-- The carrier of `e` with its two graph-vertex endpoints removed. -/
def edgeInterior (e : OrderedEdge G) : Set Plane :=
  D.edgeCarrier e \ {D.vertexPosition e.val.1, D.vertexPosition e.val.2}

/-- The planar (scalar) cross product determinant. -/
def cross2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- `CrossesAt D e f z` holds when `z` lies strictly inside one segment of
each edge line (as points of the root `openSegment` sets) and the two
segment direction vectors are transverse for `cross2`. -/
def CrossesAt (e f : OrderedEdge G) (z : Plane) : Prop :=
  ∃ (i : Fin (D.edgeLine e).segmentCount)
    (j : Fin (D.edgeLine f).segmentCount),
    z ∈ openSegment ℝ ((D.edgeLine e).knots (Fin.castSucc i))
        ((D.edgeLine e).knots (Fin.succ i)) ∧
      z ∈ openSegment ℝ ((D.edgeLine f).knots (Fin.castSucc j))
        ((D.edgeLine f).knots (Fin.succ j)) ∧
      cross2 ((D.edgeLine e).knots (Fin.succ i) -
          (D.edgeLine e).knots (Fin.castSucc i))
        ((D.edgeLine f).knots (Fin.succ j) -
          (D.edgeLine f).knots (Fin.castSucc j)) ≠ 0

/-- A good drawing: injective vertex positions, simple edge lines, no vertex
in the interior of an edge, no interior intersections of incident edges,
transverse crossings of nonincident edge pairs, and no triple interior
intersection point. -/
def IsGood : Prop :=
  Function.Injective D.vertexPosition ∧
    (∀ e : OrderedEdge G, (D.edgeLine e).IsSimple) ∧
    (∀ (e : OrderedEdge G) (v : V),
      D.vertexPosition v ∈ D.edgeCarrier e → v = e.val.1 ∨ v = e.val.2) ∧
    (∀ e f : OrderedEdge G, e ≠ f → EdgesIncident e f →
      Disjoint (D.edgeInterior e) (D.edgeInterior f)) ∧
    (∀ e f : OrderedEdge G, e ≠ f → ¬ EdgesIncident e f →
      Set.Subsingleton (D.edgeInterior e ∩ D.edgeInterior f) ∧
        ∀ z ∈ D.edgeInterior e ∩ D.edgeInterior f, D.CrossesAt e f z) ∧
    ∀ e f g : OrderedEdge G, e ≠ f → e ≠ g → f ≠ g →
      D.edgeInterior e ∩ D.edgeInterior f ∩ D.edgeInterior g = ∅

/-- The number of interior crossings of nonincident edge pairs in `D`:
half the ordered-pair count of intersecting interiors. -/
noncomputable def crossingCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : Drawing G) : ℕ := by
  classical
  exact (∑ e : OrderedEdge G, ∑ f : OrderedEdge G,
      if e ≠ f ∧ ¬ EdgesIncident e f ∧
        (D.edgeInterior e ∩ D.edgeInterior f).Nonempty then 1 else 0) / 2

end Drawing

/-- The crossing number of `G`: the infimum of crossing counts over good drawings. -/
noncomputable def crossingNumber (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  sInf { c | ∃ D : Drawing G, D.IsGood ∧ D.crossingCount G = c }

end SimpleGraph.PolygonalDrawing
