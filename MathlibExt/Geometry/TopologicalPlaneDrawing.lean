/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Basic

/-! # Topological drawings of simple graphs in the plane -/

@[expose] public section

open Set

namespace MathlibExt.Geometry

/-- **Topological plane drawing.** A drawing of a simple graph places its vertices at
separate points of the real plane and draws each edge as a continuous injective image
of `[0, 1]`, with the endpoints assigned in either order. An interior parameter of an
edge does not map to any vertex. Apart from keeping each edge's interior off every vertex,
the drawing does not constrain how different edges meet.

Source: R. Fulek and J. Pach, *Thrackles: An Improved Upper Bound*, GD 2017, §1, p. 160,
https://doi.org/10.1007/978-3-319-73915-1_14, for the arcs and vertex-avoidance rule.
Intersection conditions are imposed separately here. -/
structure TopologicalPlaneDrawing {V : Type*} (G : SimpleGraph V) where
  /-- The position of each vertex. -/
  vertex : V → ℝ × ℝ
  /-- Distinct vertices have distinct positions. -/
  vertex_injective : Function.Injective vertex
  /-- A continuous parametrization of each edge. -/
  arc : G.edgeSet → C(Icc (0 : ℝ) 1, ℝ × ℝ)
  /-- Each edge is a simple arc. -/
  arc_injective : ∀ e, Function.Injective (arc e)
  /-- The two parameters `0` and `1` give the ends of the edge in either order. -/
  arc_endpoints : ∀ e, ∃ u v : V,
    Sym2.mk u v = e.val ∧ arc e ⟨0, by simp⟩ = vertex u ∧ arc e ⟨1, by simp⟩ = vertex v
  /-- No interior parameter of an edge represents a graph vertex. -/
  arc_avoids_vertices : ∀ e (t : Icc (0 : ℝ) 1), (t : ℝ) ∈ Ioo 0 1 → ∀ v, arc e t ≠ vertex v

namespace TopologicalPlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : TopologicalPlaneDrawing G)

/-- **Full trace of a topological edge.** The image of its parameter interval, including
both endpoints.

Source: derived here from the topological drawing's arc parametrization. -/
def trace (e : G.edgeSet) : Set (ℝ × ℝ) := range (D.arc e)

/-- **Interior trace of a topological edge.** The image of the parameters strictly between
zero and one, excluding both endpoints.

Source: derived here from the topological drawing's arc parametrization. -/
def interiorTrace (e : G.edgeSet) : Set (ℝ × ℝ) :=
  {p | ∃ t : Icc (0 : ℝ) 1, (t : ℝ) ∈ Ioo 0 1 ∧ D.arc e t = p}

/-- **Common endpoint of two drawn edges.** A point representing a vertex incident with
both of the underlying graph edges.

Source: Fulek and Pach, GD 2017, abstract, p. 160, for the common-end-vertex case of a
thrackle meeting. -/
def IsCommonEndpoint (e f : G.edgeSet) (p : ℝ × ℝ) : Prop :=
  ∃ v ∈ e.val, v ∈ f.val ∧ p = D.vertex v

/-- **Local axes at a topological meeting.** There is an open neighborhood of `p`
homeomorphic to the open square `(-1, 1)²`, taking `p` to the origin and the two full
local traces to the horizontal and vertical axes. With `endpoint = true`, use instead
the nonnegative parts of those axes, including the origin. The chart constrains the
traces in the neighborhood, not merely selected subarcs passing through it.

Source: Fulek and Pach, GD 2017, abstract and §1, p. 160, for proper crossings and
non-tangent arcs. The local chart is the topological encoding used here, not a
comparison between derivative vectors. -/
def HasLocalAxes (endpoint : Bool) (e f : G.edgeSet) (p : ℝ × ℝ) : Prop :=
  ∃ (U : Set (ℝ × ℝ)) (_ : IsOpen U) (hp : p ∈ U)
    (chart : U ≃ₜ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ))),
    (chart ⟨p, hp⟩ : ℝ × ℝ) = (0, 0) ∧
    (∀ q : U, q.val ∈ D.trace e ↔
      (chart q : ℝ × ℝ).2 = 0 ∧ (endpoint = true → 0 ≤ (chart q : ℝ × ℝ).1)) ∧
    (∀ q : U, q.val ∈ D.trace f ↔
      (chart q : ℝ × ℝ).1 = 0 ∧ (endpoint = true → 0 ≤ (chart q : ℝ × ℝ).2))

end TopologicalPlaneDrawing
end MathlibExt.Geometry
