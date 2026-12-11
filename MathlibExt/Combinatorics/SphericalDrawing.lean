/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Crossing-free graph drawings on the sphere

A drawing of a finite multigraph on the unit sphere in Euclidean three-space uses a simple arc
for each nonloop edge and a Jordan curve for each loop. The drawing keeps parallel edges distinct
and permits two traces to meet only at images of common endpoints. The drawn set includes every
vertex, even an isolated one. Its complement has one face for each connected component.

The definition concerns a specified drawing, not an existence predicate for a graph. Neither
connectedness of the graph nor straightness of the edges is required.
-/

@[expose] public section

namespace Graph

/-- The two-dimensional sphere, realized as the unit sphere of Euclidean three-space. -/
noncomputable abbrev DrawingSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A crossing-free drawing of a finite multigraph `G` on `S²`. The vertices are placed
injectively. A nonloop edge has the trace of a continuous injective map from the closed unit
interval with its endpoints placed at the endpoint vertices. A loop has the trace of a continuous
injective map from the unit circle through its vertex. An edge trace contains exactly its own
endpoint vertices among the vertex images, and distinct traces meet only at common endpoints.
Parallel edges remain separate members of `G.edgeSet`.

Source: Stefan Felsner, *Geometric Graphs and Arrangements*, Vieweg, 2004, §1.1 (p. 1), §1.3
(pp. 3–4), Fig. 1.3 and the remark after Theorem 1.3 on loops and multiple edges,
<https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf>. -/
structure SphericalDrawing {V E : Type*} (G : Graph V E) where
  /-- The vertex set of the drawn multigraph is finite. -/
  finite_vertices : G.vertexSet.Finite
  /-- The edge set of the drawn multigraph is finite. -/
  finite_edges : G.edgeSet.Finite
  /-- Distinct vertices occupy distinct points of the sphere. -/
  vertex : G.vertexSet ↪ DrawingSphere
  /-- The subset of the sphere traced by each edge. -/
  edgeTrace : G.edgeSet → Set DrawingSphere
  /-- Every edge trace is a simple arc between different endpoints, or a Jordan curve through
  the common endpoint of a loop. The order of the two ends is immaterial. -/
  edgeTrace_spec : ∀ e : G.edgeSet, ∃ u v : G.vertexSet, G.IsLink e.val u.val v.val ∧
    ((u ≠ v ∧ ∃ a : unitInterval → DrawingSphere,
        Continuous a ∧ Function.Injective a ∧ a 0 = vertex u ∧ a 1 = vertex v ∧
          Set.range a = edgeTrace e) ∨
      (u = v ∧ ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → DrawingSphere,
        Continuous c ∧ Function.Injective c ∧ vertex u ∈ Set.range c ∧
          Set.range c = edgeTrace e))
  /-- A drawn vertex belongs to an edge trace exactly when it is incident to that edge. -/
  vertex_mem_edgeTrace : ∀ (e : G.edgeSet) (v : G.vertexSet),
    vertex v ∈ edgeTrace e ↔ G.Inc e.val v.val
  /-- Distinct edge traces intersect only at drawn vertices incident to both edges. -/
  edgeTrace_inter_subset : ∀ ⦃e f : G.edgeSet⦄, e ≠ f →
    edgeTrace e ∩ edgeTrace f ⊆ vertex '' {v | G.Inc e.val v.val ∧ G.Inc f.val v.val}

namespace SphericalDrawing

variable {V E : Type*} {G : Graph V E}

/-- The drawn subset of the sphere: all vertex images and all edge traces. Isolated vertices
are included. -/
def carrier (D : SphericalDrawing G) : Set DrawingSphere :=
  Set.range D.vertex ∪ ⋃ e, D.edgeTrace e

/-- The faces of a crossing-free drawing are the connected components of the complement of
its carrier in `S²`. A component is taken only at a point of the complement, so the empty set
is not counted as a face and there is no distinguished outer face.

Source: Stefan Felsner, *Geometric Graphs and Arrangements*, Vieweg, 2004, §1.3 (pp. 3–4),
<https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf>. -/
def faces (D : SphericalDrawing G) : Set (Set DrawingSphere) :=
  {F | ∃ x ∈ D.carrierᶜ, connectedComponentIn D.carrierᶜ x = F}

end SphericalDrawing
end Graph
