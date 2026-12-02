/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Doubly-connected edge lists

A doubly-connected edge list stores the subdivision induced by a planar straight-line graph in
three finite tables: a vertex stores its coordinates and an outgoing half-edge; a half-edge
stores its origin, oppositely directed twin, left face, and the successor and predecessor around
that face; a face stores a representative of its outer boundary (except at infinity) and one
representative for each inner boundary. The graph need not be connected. Bridges
are represented by two distinct half-edges even when they have the same left face. A boundary is
a walk, not necessarily a simple polygon.

The records can be inspected without geometric predicates. `DoublyConnectedEdgeList.IsValid`
relates them to a straight-line drawing and the connected components of its complement. It does
not assert that every drawing has such a representation or construct one.

Sources: D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 10; Utrecht
University, *Geometric Algorithms*, “Subdivision representation and map overlay”, slides 11
and 21–24, 2023.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

namespace DoublyConnectedEdgeList

/-- A vertex record stores coordinates and an index of a half-edge leaving the vertex. -/
structure Vertex (𝕜 : Type*) (nHalfEdges : Nat) where
  point : 𝕜 × 𝕜
  outgoing : Fin nHalfEdges

/-- A directed half-edge record. The twin gives the destination through its own origin. -/
structure HalfEdge (nVertices nHalfEdges nFaces : Nat) where
  origin : Fin nVertices
  twin : Fin nHalfEdges
  left : Fin nFaces
  next : Fin nHalfEdges
  previous : Fin nHalfEdges

/-- One representative per boundary walk; the unbounded face has no outer representative. -/
structure Face (nHalfEdges : Nat) where
  outer : Option (Fin nHalfEdges)
  inner : List (Fin nHalfEdges)

end DoublyConnectedEdgeList

/-- The finite vertex, directed half-edge, and face tables of a doubly-connected edge list.
`IsValid` states when these tables represent a planar subdivision. -/
structure DoublyConnectedEdgeList (𝕜 : Type*) (nVertices nHalfEdges nFaces : Nat) where
  vertices : Vector (DoublyConnectedEdgeList.Vertex 𝕜 nHalfEdges) nVertices
  halfEdges : Vector (DoublyConnectedEdgeList.HalfEdge nVertices nHalfEdges nFaces) nHalfEdges
  faces : Vector (DoublyConnectedEdgeList.Face nHalfEdges) nFaces

namespace DoublyConnectedEdgeList

open Function Set

variable {𝕜 : Type*} {nv nh nf : Nat} (d : DoublyConnectedEdgeList 𝕜 nv nh nf)

/-- The origin of a directed half-edge. -/
def origin (e : Fin nh) : Fin nv := d.halfEdges[e].origin

/-- The oppositely directed half-edge of the same undirected edge. -/
def twin (e : Fin nh) : Fin nh := d.halfEdges[e].twin

/-- The destination is the origin of the half-edge's twin. -/
def destination (e : Fin nh) : Fin nv := d.origin (d.twin e)

/-- The face on the left of a directed half-edge. -/
def left (e : Fin nh) : Fin nf := d.halfEdges[e].left

/-- The next half-edge in the same face-boundary walk. -/
def next (e : Fin nh) : Fin nh := d.halfEdges[e].next

/-- The previous half-edge in the same face-boundary walk. -/
def previous (e : Fin nh) : Fin nh := d.halfEdges[e].previous

/-- The stored representatives of a face, with the outer boundary first if present. -/
def boundaryRoots (f : Fin nf) : List (Fin nh) := d.faces[f].outer.toList ++ d.faces[f].inner

/-- A boundary can reach a half-edge by following the `next` field some number of times. -/
def ReachesOnBoundary (root e : Fin nh) : Prop := ∃ k : Nat, (d.next^[k]) root = e

/-- The pointer invariants: opposite twin pairs, consecutive half-edges with the same left face,
and exactly one stored representative for each boundary walk, counted by its position in the
face record. The outgoing field rules out isolated vertices. -/
structure IsCombinatorial : Prop where
  twin_involutive : Involutive d.twin
  twin_ne : ∀ e, d.twin e ≠ e
  next_previous : LeftInverse d.next d.previous
  previous_next : LeftInverse d.previous d.next
  origin_next : ∀ e, d.origin (d.next e) = d.destination e
  left_next : ∀ e, d.left (d.next e) = d.left e
  outgoing_origin : ∀ v : Fin nv, d.origin d.vertices[v].outgoing = v
  root_left : ∀ (f : Fin nf) (r : Fin nh), r ∈ d.boundaryRoots f → d.left r = f
  unique_root : ∀ e : Fin nh,
    ∃! i : Fin (d.boundaryRoots (d.left e)).length,
      d.ReachesOnBoundary ((d.boundaryRoots (d.left e)).get i) e

/-- The twin reverses the endpoints; its destination is the original origin. -/
theorem destination_twin (h : d.IsCombinatorial) (e : Fin nh) :
    d.destination (d.twin e) = d.origin e :=
  congrArg d.origin (h.twin_involutive e)

/-- Follow `next` until the first return to `start`, listing `start` once. The number of half-edges
bounds the traversal even on malformed tables; `none` signifies no return within that bound.
Each visited half-edge incurs one lookup, and reversing the collected list takes a linear pass. -/
def walkBoundary (start : Fin nh) : Option (List (Fin nh)) :=
  let rec visit : Nat → Fin nh → List (Fin nh) → Option (List (Fin nh))
    | 0, _, _ => none
    | fuel + 1, e, rev =>
      let rev := e :: rev
      let next := d.next e
      if next = start then some rev.reverse else visit fuel next rev
  visit nh start []

/-- Walk a face's stored boundary components, retaining the order of their representatives. -/
def walkFace (f : Fin nf) : Option (List (List (Fin nh))) :=
  (d.boundaryRoots f).mapM d.walkBoundary

variable (r : DoublyConnectedEdgeList ℝ nv nh nf)

/-- Coordinates at the origin of a half-edge. -/
def startPoint (e : Fin nh) : ℝ × ℝ := r.vertices[r.origin e].point

/-- Coordinates at the destination of a half-edge. -/
def endPoint (e : Fin nh) : ℝ × ℝ := r.vertices[r.destination e].point

/-- The geometric segment underlying a directed half-edge, including both endpoints. -/
def edgeSegment (e : Fin nh) : Set (ℝ × ℝ) := segment ℝ (r.startPoint e) (r.endPoint e)

/-- The point set occupied by the drawing, with each undirected edge covered by both halves. -/
def drawing : Set (ℝ × ℝ) := ⋃ e : Fin nh, r.edgeSegment e

/-- Injective vertex locations, positive-length edges, and no intersections except at common
endpoints of distinct undirected edges. Together with `IsCombinatorial.outgoing_origin`, this
also excludes any vertex in an edge interior. -/
def IsStraightLineGraph : Prop :=
  Injective (fun v : Fin nv => r.vertices[v].point) ∧
  (∀ e, r.origin e ≠ r.destination e) ∧
  ∀ e f : Fin nh, f ≠ e → f ≠ r.twin e →
    r.edgeSegment e ∩ r.edgeSegment f ⊆
      ({r.startPoint e, r.endPoint e} : Set (ℝ × ℝ)) ∩ {r.startPoint f, r.endPoint f}

/-- A direction vector along a half-edge, from origin to destination. -/
def vector (e : Fin nh) : ℝ × ℝ := r.endPoint e - r.startPoint e

/-- Four sectors in one clockwise turn measured from the nonzero reference ray `a`. The starting
ray is last: it is selected only after a full turn. The intermediate axis is the opposite ray. -/
noncomputable def clockwiseSector (a b : ℝ × ℝ) : Nat :=
  if cross a b < 0 then 0
  else if 0 < cross a b then 2
  else if a.1 * b.1 + a.2 * b.2 < 0 then 1
  else 3

/-- Strict clockwise order of distinct nonzero rays, starting just after the reference ray `a`.
Inside either open half-plane, the sign of the cross product breaks sector ties. -/
def ClockwiseBefore (a b c : ℝ × ℝ) : Prop :=
  clockwiseSector a b < clockwiseSector a c ∨
    clockwiseSector a b = clockwiseSector a c ∧ cross b c < 0

/-- The next outgoing ray is the first encountered clockwise from the incoming half-edge's twin.
At a degree-one vertex it is that twin, after a full turn. -/
def FollowsRotation : Prop :=
  ∀ e f : Fin nh, r.origin f = r.destination e → f ≠ r.next e →
    ClockwiseBefore (r.vector (r.twin e)) (r.vector (r.next e)) (r.vector f)

/-- Twice the signed area by the shoelace sum over the directed boundary. Traversing a bridge in
both directions contributes zero. -/
noncomputable def signedAreaTwice (es : List (Fin nh)) : ℝ :=
  (es.map fun e => cross (r.startPoint e) (r.endPoint e)).sum

/-- A point moved left of the midpoint of a directed edge by `t` times its left normal. -/
noncomputable def leftOfMidpoint (e : Fin nh) (t : ℝ) : ℝ × ℝ :=
  let a := r.startPoint e
  let b := r.endPoint e
  let v := r.vector e
  ((a.1 + b.1) / 2 - t * v.2, (a.2 + b.2) / 2 + t * v.1)

/-- A geometric realization of the stored face indices by the components of the complement.
The left label of a half-edge is tested at sufficiently small positive displacements from an
interior point. There is one unbounded face and only bounded faces have outer representatives.
The outer boundary goes counterclockwise; inner walks go clockwise or have zero signed area
when they merely go around a tree. -/
def FacesRealized : Prop :=
  ∃ region : Fin nf → Set (ℝ × ℝ),
    Injective region ∧
    (∀ f, ∃ p ∉ r.drawing, region f = connectedComponentIn r.drawingᶜ p) ∧
    (∀ p ∉ r.drawing, ∃ f, region f = connectedComponentIn r.drawingᶜ p) ∧
    (∀ e, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → r.leftOfMidpoint e t ∈ region (r.left e)) ∧
    (∃! f, ¬ Bornology.IsBounded (region f)) ∧
    ∀ f,
      (r.faces[f].outer.isSome = true ↔ Bornology.IsBounded (region f)) ∧
      (∀ e, r.faces[f].outer = some e →
        ∃ es, r.walkBoundary e = some es ∧ 0 < r.signedAreaTwice es) ∧
      (∀ e ∈ r.faces[f].inner,
        ∃ es, r.walkBoundary e = some es ∧ r.signedAreaTwice es ≤ 0)

/-- Valid DCEL records encode the faces of a planar straight-line graph without isolated vertices.
The combinatorial and geometric requirements together fix the boundary walks and left-face labels,
without requiring the graph to be connected or simple-polygon boundaries. -/
def IsValid : Prop :=
  r.IsCombinatorial ∧ r.IsStraightLineGraph ∧ r.FollowsRotation ∧ r.FacesRealized

end DoublyConnectedEdgeList

end Cslib.Algorithms.Lean.Geometry
