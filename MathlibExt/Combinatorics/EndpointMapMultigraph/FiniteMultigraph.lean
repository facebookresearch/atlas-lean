/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.Conductance
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Finite multigraphs, cut conductance and degree-preserving induced subgraphs

Finite undirected multigraphs given by endpoint maps, their loop-once degrees and volumes, cut
sizes, the conductance of admissible cuts and of the graph, `φ`-expanders, induced subgraphs,
the induced subgraph completed with self-loops so that degrees are preserved, and near
expansion.

Sources: T. Saranurak and D. Wang, *Expander decomposition and pruning: faster, stronger, and
simpler*, Proc. SODA 2019, pp. 2616–2635, doi:10.1137/1.9781611975482.162, §1 with footnote 1
and Definition 3.1 in §3.1; arXiv:1812.08958v2. The range `0 < φ ≤ 1`, the exclusion of cuts
with a zero-volume side, and the value `1` when no cut is admissible are conventions of this
formalization.
-/

@[expose] public section

namespace EndpointMapMultigraph

/-- A finite undirected multigraph: finite vertex and edge types with decidable equality and
two endpoint maps. Distinct edges with the same endpoints are kept, and an edge with equal
endpoints is a self-loop. -/
structure FiniteMultigraph where
  Vertex : Type
  Edge : Type
  vertexFintype : Fintype Vertex
  edgeFintype : Fintype Edge
  vertexDecEq : DecidableEq Vertex
  edgeDecEq : DecidableEq Edge
  end₁ : Edge → Vertex
  end₂ : Edge → Vertex

attribute [instance] FiniteMultigraph.vertexFintype FiniteMultigraph.edgeFintype
  FiniteMultigraph.vertexDecEq FiniteMultigraph.edgeDecEq

namespace FiniteMultigraph

/-- The edge weight `1/2` on a self-loop and `1` on any other edge. -/
noncomputable def loopOnceWeight (G : FiniteMultigraph) (e : G.Edge) : ℝ :=
  if G.end₁ e = G.end₂ e then 1 / 2 else 1

/-- The degree of `v`: its weighted degree under `loopOnceWeight`. -/
noncomputable def degree (G : FiniteMultigraph) (v : G.Vertex) : ℝ :=
  EndpointMapMultigraph.weightedDegree G.end₁ G.end₂ G.loopOnceWeight v

/-- The volume of `S`: the sum of the degrees of the vertices of `S`. -/
noncomputable def volume (G : FiniteMultigraph) (S : Finset G.Vertex) : ℝ :=
  EndpointMapMultigraph.volume G.end₁ G.end₂ G.loopOnceWeight S

/-- The number of edges with exactly one endpoint in `S`. -/
noncomputable def cutSize (G : FiniteMultigraph) (S : Finset G.Vertex) : ℕ :=
  (EndpointMapMultigraph.cut G.end₁ G.end₂ S).card

/-- `S` is an admissible cut when both `S` and its complement have positive volume. -/
def IsAdmissibleCut (G : FiniteMultigraph) (S : Finset G.Vertex) : Prop :=
  0 < G.volume S ∧ 0 < G.volume (Finset.univ \ S)

/-- The conductance of an admissible cut `S`: `cutSize S / min (volume S) (volume Sᶜ)`. -/
noncomputable def cutConductance (G : FiniteMultigraph) (S : Finset G.Vertex)
    (_hS : G.IsAdmissibleCut S) : ℝ :=
  (G.cutSize S : ℝ) / min (G.volume S) (G.volume (Finset.univ \ S))

/-- The conductance of `G`: the minimum of `cutConductance S` over the admissible cuts `S`, or
`1` when there is no admissible cut. -/
noncomputable def conductance (G : FiniteMultigraph) : ℝ := by
  classical
  let cuts := (Finset.univ : Finset (Finset G.Vertex)).filter G.IsAdmissibleCut
  let values := cuts.attach.image fun S =>
    G.cutConductance S.val (Finset.mem_filter.mp S.property).2
  exact if h : values.Nonempty then values.min' h else 1

/-- `G` is a `φ`-expander when `0 < φ ≤ 1` and `φ ≤ G.conductance`. -/
def IsExpander (G : FiniteMultigraph) (φ : ℝ) : Prop :=
  0 < φ ∧ φ ≤ 1 ∧ φ ≤ G.conductance

/-- The induced graph on `S`, retaining exactly the edges with both endpoints in `S`. -/
noncomputable def induce (G : FiniteMultigraph) (S : Finset G.Vertex) : FiniteMultigraph :=
    { Vertex := {v : G.Vertex // v ∈ S}
      Edge := {e : G.Edge // G.end₁ e ∈ S ∧ G.end₂ e ∈ S}
      vertexFintype := inferInstance
      edgeFintype := inferInstance
      vertexDecEq := inferInstance
      edgeDecEq := inferInstance
      end₁ := fun e => ⟨G.end₁ e.val, e.property.1⟩
      end₂ := fun e => ⟨G.end₂ e.val, e.property.2⟩ }

/-- The number of edges incident to `v` that have exactly one endpoint in `S`. -/
noncomputable def boundaryDegree (G : FiniteMultigraph) (S : Finset G.Vertex)
    (v : G.Vertex) : ℕ :=
  (EndpointMapMultigraph.incident G.end₁ G.end₂ v
    (EndpointMapMultigraph.cut G.end₁ G.end₂ S)).card

/-- The induced graph on `S` with `boundaryDegree S v` added self-loops at each `v ∈ S`. -/
noncomputable def degreePreservingInduce (G : FiniteMultigraph)
    (S : Finset G.Vertex) : FiniteMultigraph :=
    { Vertex := (G.induce S).Vertex
      Edge := (G.induce S).Edge ⊕
        (Σ v : {v : G.Vertex // v ∈ S}, Fin (G.boundaryDegree S v.val))
      vertexFintype := inferInstance
      edgeFintype := inferInstance
      vertexDecEq := inferInstance
      edgeDecEq := inferInstance
      end₁ := Sum.elim (G.induce S).end₁ (fun p => p.1)
      end₂ := Sum.elim (G.induce S).end₂ (fun p => p.1) }

/-- `A` is nearly `φ`-expanding in `G` when `0 < φ ≤ 1` and `φ * volume T ≤ cutSize T` for
every `T ⊆ A` with `volume T ≤ volume A / 2`, volumes and cuts taken in `G`. -/
def IsNearlyExpanding (G : FiniteMultigraph) (φ : ℝ) (A : Finset G.Vertex) : Prop :=
  0 < φ ∧ φ ≤ 1 ∧
    ∀ T : Finset G.Vertex, T ⊆ A → G.volume T ≤ G.volume A / 2 →
      φ * G.volume T ≤ (G.cutSize T : ℝ)

end FiniteMultigraph

end EndpointMapMultigraph
