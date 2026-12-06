/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace Cslib.Algorithms.Lean.DoublyConnectedEdgeList

/-- A finite straight-line graph; vertices are precisely its segment endpoints. -/
structure PlaneGraph where
  segments : Finset (ℂ × ℂ)
  positive_length : ∀ e ∈ segments, e.1 ≠ e.2
  meet_only_at_endpoints : ∀ e ∈ segments, ∀ d ∈ segments, e ≠ d →
    segment ℝ e.1 e.2 ∩ segment ℝ d.1 d.2 ⊆ {e.1, e.2} ∩ {d.1, d.2}

def PlaneGraph.support (g : PlaneGraph) : Set ℂ :=
  {p | ∃ e ∈ g.segments, p ∈ segment ℝ e.1 e.2}

def PlaneGraph.vertices (g : PlaneGraph) : Set ℂ :=
  {p | ∃ e ∈ g.segments, p = e.1 ∨ p = e.2}

/-- Nonempty connected components, including components of complements of faces. -/
def IsComponent (s c : Set ℂ) : Prop :=
  ∃ p ∈ s, c = connectedComponentIn s p

structure VertexRecord (halfEdges : ℕ) where
  position : ℂ
  incident : Fin halfEdges

structure HalfEdgeRecord (vertices halfEdges faces : ℕ) where
  twin : Fin halfEdges
  org : Fin vertices
  left : Fin faces
  next : Fin halfEdges
  prev : Fin halfEdges

structure FaceRecord (halfEdges : ℕ) where
  outer : Option (Fin halfEdges)
  inner : List (Fin halfEdges)

structure Records where
  vertexCount : ℕ
  halfEdgeCount : ℕ
  faceCount : ℕ
  vertex : Fin vertexCount → VertexRecord halfEdgeCount
  halfEdge : Fin halfEdgeCount → HalfEdgeRecord vertexCount halfEdgeCount faceCount
  face : Fin faceCount → FaceRecord halfEdgeCount

def Records.origin (d : Records) (e : Fin d.halfEdgeCount) : ℂ :=
  (d.vertex (d.halfEdge e).org).position

def Records.destination (d : Records) (e : Fin d.halfEdgeCount) : ℂ :=
  d.origin (d.halfEdge e).twin

/-- Stop on returning to the representative; each recursive step reads one next pointer. -/
def walk (d : Records) (start : Fin d.halfEdgeCount) :
    ℕ → Fin d.halfEdgeCount → List (Fin d.halfEdgeCount) × ℕ
  | 0, _ => ([], 0)
  | n + 1, e =>
    let next := (d.halfEdge e).next
    if next = start then ([e], 1)
    else
      let tail := walk d start n next
      (e :: tail.1, tail.2 + 1)

def Records.cycle (d : Records) (e : Fin d.halfEdgeCount) : List (Fin d.halfEdgeCount) :=
  (walk d e d.halfEdgeCount e).1

def Records.cycleSupport (d : Records) (e : Fin d.halfEdgeCount) : Set ℂ :=
  {p | ∃ h ∈ d.cycle e, p ∈ segment ℝ (d.origin h) (d.destination h)}

/-- Twice the oriented area; bridge traversals cancel in this sum. -/
def Records.orientedArea (d : Records) (e : Fin d.halfEdgeCount) : ℝ :=
  ((d.cycle e).map fun h =>
    (d.origin h).re * (d.destination h).im -
      (d.origin h).im * (d.destination h).re).sum

/-- Clockwise turn in `(0, 2π]`, with a full turn for the same outgoing ray. -/
noncomputable def clockwiseTurn (u v : ℂ) : ℝ :=
  let angle := -(v / u).arg
  if 0 < angle then angle else angle + 2 * Real.pi

def Records.representatives (d : Records) (f : Fin d.faceCount) : List (Fin d.halfEdgeCount) :=
  (d.face f).outer.toList ++ (d.face f).inner

/-- Output lists and actual next-pointer reads for all stored representatives. -/
def Records.boundaryTraversal (d : Records) (f : Fin d.faceCount) :
    List (Fin d.halfEdgeCount) × ℕ :=
  (d.representatives f).foldr (fun e tail =>
    let c := walk d e d.halfEdgeCount e
    (c.1 ++ tail.1, c.2 + tail.2)) ([], 0)

/-- Geometric and pointer invariants of a DCEL, allowing bridges and disconnected graphs. -/
structure Represents (g : PlaneGraph) (d : Records) where
  vertex_positions : Function.Injective (fun v => (d.vertex v).position)
  vertices_exact : Set.range (fun v => (d.vertex v).position) = g.vertices
  vertex_incident : ∀ v, (d.halfEdge (d.vertex v).incident).org = v
  edgeEncoding : Fin d.halfEdgeCount ≃ ({e // e ∈ g.segments} × Bool)
  origin_encoding : ∀ h, d.origin h =
    if (edgeEncoding h).2 then (edgeEncoding h).1.val.2 else (edgeEncoding h).1.val.1
  twin_encoding : ∀ h, edgeEncoding (d.halfEdge h).twin =
    ((edgeEncoding h).1, !(edgeEncoding h).2)
  twin_involutive : ∀ h, (d.halfEdge (d.halfEdge h).twin).twin = h
  next_prev : ∀ h, (d.halfEdge (d.halfEdge h).next).prev = h
  prev_next : ∀ h, (d.halfEdge (d.halfEdge h).prev).next = h
  next_origin : ∀ h, (d.halfEdge (d.halfEdge h).next).org = (d.halfEdge (d.halfEdge h).twin).org
  next_left : ∀ h, (d.halfEdge (d.halfEdge h).next).left = (d.halfEdge h).left
  next_clockwise : ∀ h k, (d.halfEdge k).org = (d.halfEdge (d.halfEdge h).twin).org →
    clockwiseTurn (d.origin h - d.destination h)
      (d.destination (d.halfEdge h).next - d.destination h) ≤
    clockwiseTurn (d.origin h - d.destination h) (d.destination k - d.destination h)
  region : Fin d.faceCount → Set ℂ
  face_components : ∀ f, IsComponent g.supportᶜ (region f)
  faces_complete : ∀ c, IsComponent g.supportᶜ c → ∃ f, region f = c
  faces_distinct : Function.Injective region
  unbounded : Fin d.faceCount
  unbounded_exact : ∀ f, ¬ Bornology.IsBounded (region f) ↔ f = unbounded
  left_geometric : ∀ h, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε,
    (d.origin h + d.destination h) / 2 +
      (t : ℂ) * Complex.I * (d.destination h - d.origin h) ∈ region (d.halfEdge h).left
  cycle_nonempty : ∀ h, (d.cycle h).head? = some h
  cycle_nodup : ∀ h, (d.cycle h).Nodup
  cycle_closed : ∀ h, ∃ last, (d.cycle h).getLast? = some last ∧ (d.halfEdge last).next = h
  representatives_left : ∀ f h, h ∈ d.representatives f → (d.halfEdge h).left = f
  boundary_enumeration : ∀ f,
    (d.boundaryTraversal f).1.Nodup ∧
      ∀ h, h ∈ (d.boundaryTraversal f).1 ↔ (d.halfEdge h).left = f
  boundary_geometry : ∀ f, frontier (region f) =
    {p | ∃ h ∈ (d.boundaryTraversal f).1, p ∈ segment ℝ (d.origin h) (d.destination h)}
  outer_none : ∀ f, (d.face f).outer = none ↔ f = unbounded
  outer_geometry : ∀ f h, (d.face f).outer = some h →
    0 < d.orientedArea h ∧ ∃ c, IsComponent (region f)ᶜ c ∧
      ¬ Bornology.IsBounded c ∧ d.cycleSupport h = frontier c
  inner_geometry : ∀ f h, h ∈ (d.face f).inner →
    d.orientedArea h ≤ 0 ∧ ∃ c, IsComponent (region f)ᶜ c ∧
      Bornology.IsBounded c ∧ d.cycleSupport h = frontier c
  holes_exact : ∀ f c, IsComponent (region f)ᶜ c → Bornology.IsBounded c →
    ∃! h, h ∈ (d.face f).inner ∧ d.cycleSupport h = frontier c
  traversal_cost : ∀ f, (d.boundaryTraversal f).2 = (d.boundaryTraversal f).1.length

/-- **Doubly-connected edge list.** Every finite positive-length planar straight-line graph,
with exactly the endpoints as vertices, has finite vertex, opposite-half-edge and face records
representing its planar subdivision. The graph may be empty or disconnected. Records store
incident half-edges, twins, origins, left faces, inverse next/previous pointers, and outer and
inner boundary representatives. Next pointers follow the geometric rotation at each vertex.
Bounded faces have one counterclockwise outer cycle; the unbounded face has none. Each hole
has one clockwise inner cycle. Cycles may repeat vertices and traverse bridges in both
directions; a degenerate inner boundary enclosing only a tree has zero oriented area.
Enumerating a face visits every incident half-edge once and uses exactly one next-pointer
read per output half-edge (constant-time record access and list construction).

Sources: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 10, “Doubly-connected Edge List”,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf;
Utrecht University, *Geometric Algorithms*, 2023, “Subdivision representation and map overlay”,
slides 11 and 24, https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides2b.pdf. -/
def_wanted doublyConnectedEdgeList (g : PlaneGraph) : {d : Records // Nonempty (Represents g d)}

end Cslib.Algorithms.Lean.DoublyConnectedEdgeList
