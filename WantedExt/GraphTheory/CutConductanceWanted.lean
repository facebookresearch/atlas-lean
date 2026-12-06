/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.Conductance
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace WantedExt.GraphTheory.CutConductance

/-- A finite undirected multigraph, retaining distinct edges with the same endpoints. -/
structure FiniteMultigraph where
  Vertex : Type
  Edge : Type
  vertexFintype : Fintype Vertex
  edgeFintype : Fintype Edge
  end₁ : Edge → Vertex
  end₂ : Edge → Vertex

attribute [instance] FiniteMultigraph.vertexFintype FiniteMultigraph.edgeFintype

namespace FiniteMultigraph

/-- Half-weight loops convert endpoint-incidence degree to the loop-once convention. -/
noncomputable def loopOnceWeight (G : FiniteMultigraph) (e : G.Edge) : ℝ := by
  classical
  exact if G.end₁ e = G.end₂ e then 1 / 2 else 1

noncomputable def degree (G : FiniteMultigraph) (v : G.Vertex) : ℝ := by
  classical
  exact EndpointMapMultigraph.weightedDegree G.end₁ G.end₂ G.loopOnceWeight v

noncomputable def volume (G : FiniteMultigraph) (S : Finset G.Vertex) : ℝ := by
  classical
  exact EndpointMapMultigraph.volume G.end₁ G.end₂ G.loopOnceWeight S

/-- The number of edges with exactly one endpoint in `S`; loops never contribute. -/
noncomputable def cutSize (G : FiniteMultigraph) (S : Finset G.Vertex) : ℕ :=
  (EndpointMapMultigraph.cut G.end₁ G.end₂ S).card

/-- Cuts with a zero-volume side are excluded. -/
def IsAdmissibleCut (G : FiniteMultigraph) (S : Finset G.Vertex) : Prop := by
  classical
  exact 0 < G.volume S ∧ 0 < G.volume (Finset.univ \ S)

noncomputable def cutConductance (G : FiniteMultigraph) (S : Finset G.Vertex)
    (_hS : G.IsAdmissibleCut S) : ℝ := by
  classical
  exact (G.cutSize S : ℝ) / min (G.volume S) (G.volume (Finset.univ \ S))

/-- The minimum over positive-volume cuts, or `1` if there are no such cuts. -/
noncomputable def conductance (G : FiniteMultigraph) : ℝ := by
  classical
  let cuts := (Finset.univ : Finset (Finset G.Vertex)).filter G.IsAdmissibleCut
  let values := cuts.attach.image fun S =>
    G.cutConductance S.val (Finset.mem_filter.mp S.property).2
  exact if h : values.Nonempty then values.min' h else 1

/-- A `φ`-expander has conductance at least `φ`, for `0 < φ ≤ 1`. -/
def IsExpander (G : FiniteMultigraph) (φ : ℝ) : Prop :=
  0 < φ ∧ φ ≤ 1 ∧ φ ≤ G.conductance

/-- The induced graph on `S`, retaining exactly the edges with both endpoints in `S`. -/
noncomputable def induce (G : FiniteMultigraph) (S : Finset G.Vertex) : FiniteMultigraph := by
  classical
  exact
    { Vertex := {v : G.Vertex // v ∈ S}
      Edge := {e : G.Edge // G.end₁ e ∈ S ∧ G.end₂ e ∈ S}
      vertexFintype := inferInstance
      edgeFintype := inferInstance
      end₁ := fun e => ⟨G.end₁ e.val, e.property.1⟩
      end₂ := fun e => ⟨G.end₂ e.val, e.property.2⟩ }

/-- The number of cut edges incident to `v`, indexing the added self-loops at `v ∈ S`. -/
noncomputable def boundaryDegree (G : FiniteMultigraph) (S : Finset G.Vertex)
    (v : G.Vertex) : ℕ :=
  (EndpointMapMultigraph.incident G.end₁ G.end₂ v
    (EndpointMapMultigraph.cut G.end₁ G.end₂ S)).card

/-- The induced graph with one added self-loop for each lost incident edge at each vertex. -/
noncomputable def degreePreservingInduce (G : FiniteMultigraph)
    (S : Finset G.Vertex) : FiniteMultigraph := by
  classical
  exact
    { Vertex := (G.induce S).Vertex
      Edge := (G.induce S).Edge ⊕
        (Σ v : {v : G.Vertex // v ∈ S}, Fin (G.boundaryDegree S v.val))
      vertexFintype := inferInstance
      edgeFintype := inferInstance
      end₁ := Sum.elim (G.induce S).end₁ (fun p => p.1)
      end₂ := Sum.elim (G.induce S).end₂ (fun p => p.1) }

/-- Near expansion uses cuts in `G`, including edges leaving `A`. -/
def IsNearlyExpanding (G : FiniteMultigraph) (φ : ℝ) (A : Finset G.Vertex) : Prop :=
  0 < φ ∧ φ ≤ 1 ∧
    ∀ T : Finset G.Vertex, T ⊆ A → G.volume T ≤ G.volume A / 2 →
      φ * G.volume T ≤ (G.cutSize T : ℝ)

end FiniteMultigraph

/-- Cut conductance and expansion use the loop-once degrees and positive-volume cuts defined
above. For every finite undirected multigraph, the degree equals the number of incident edges,
including each self-loop once. At each vertex of `S`, the number of added self-loops is
`deg_G(v) - deg_{G[S]}(v)`, so the completed induced graph preserves the original degree.
Its conductance is at most that of the ordinary induced graph. Both conductances use the
empty-cut-family value `1`; isolated vertices are not positive-volume cuts. Near expansion
counts all cut edges in the original graph, including edges leaving the enclosing set.

Sources: Thatchaphol Saranurak and Di Wang, *Expander Decomposition and Pruning: Faster,
Stronger, and Simpler*, SODA 2019, https://arxiv.org/abs/1812.08958;
Ravi Kannan, Santosh Vempala, and Adrian Vetta, *On Clusterings: Good, Bad and Spectral*,
J. ACM 51(3), 2004. -/
public theorem_wanted cutConductanceAndDegreePreservingInducedSubgraphs (G : FiniteMultigraph) :
    (∀ v : G.Vertex, G.degree v =
      ((EndpointMapMultigraph.incident G.end₁ G.end₂ v Finset.univ).card : ℝ)) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.boundaryDegree S v : ℝ) = G.degree v - (G.induce S).degree ⟨v, hv⟩) ∧
    (∀ (S : Finset G.Vertex) (v : G.Vertex) (hv : v ∈ S),
      (G.degreePreservingInduce S).degree ⟨v, hv⟩ = G.degree v) ∧
    (∀ S : Finset G.Vertex,
      (G.degreePreservingInduce S).conductance ≤ (G.induce S).conductance)

end WantedExt.GraphTheory.CutConductance
