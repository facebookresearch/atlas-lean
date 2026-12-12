/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sabidussi eulerian cycle decomposition

`OPG-46606` (Sabidussi): a loopless eulerian multigraph of minimum
degree 4 admits a decomposition into circuits none of which contains
two consecutive edges of a prescribed eulerian tour. Digons (2-circuits)
are allowed.
UnsolvedMath record `OPG-46606`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Union
public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Batteries.Util.ProofWanted

open EndpointMapMultigraph

@[expose] public section

namespace MathlibExt.GraphTheory.SabidussiEulerianDecompositionWanted

/-- An undirected edge joins two vertices (in either orientation).
Source: OPG-46606 (http://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_prescirbed_eulerian_tour).
UnsolvedMath record `OPG-46606`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. -/
def Joins {V E : Type*} (end₁ end₂ : E → V) (e : E) (u v : V) : Prop :=
  (end₁ e = u ∧ end₂ e = v) ∨ (end₁ e = v ∧ end₂ e = u)

/-- Eulerian tour over a multigraph: a closed trail covering every edge
exactly once, with an explicit vertex route witnessing continuity.
Source: OPG-46606 (http://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_prescirbed_eulerian_tour).
UnsolvedMath record `OPG-46606`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. -/
structure EulerTour {V E : Type*} (end₁ end₂ : E → V) where
  /-- The tour's edges in traversal order. -/
  edges : List E
  /-- Vertex route: `route i` is where edge `i` starts. -/
  route : Fin (edges.length + 1) → V
  /-- The tour is closed. -/
  closed : route 0 = route (Fin.last _)
  /-- Consecutive route vertices are joined by the tour edge. -/
  steps : ∀ i : Fin edges.length,
    Joins end₁ end₂ (edges[i]) (route i.castSucc) (route i.succ)
  /-- No edge is repeated. -/
  nodup : edges.Nodup
  /-- Every edge is covered. -/
  covers : ∀ e : E, e ∈ edges
  /-- The tour is nonempty. -/
  pos : 0 < edges.length

/-- Cyclic successor position in the tour's edge list. -/
def nextPos {V E : Type*} {end₁ end₂ : E → V} (T : EulerTour end₁ end₂)
    (i : Fin T.edges.length) : Fin T.edges.length :=
  if hh : i.val + 1 < T.edges.length then ⟨i.val + 1, hh⟩ else ⟨0, T.pos⟩

/-- Two edges are consecutive on the tour: successive positions
(cyclically, including the wrap-around pair).
Source: OPG-46606 (http://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_prescirbed_eulerian_tour).
UnsolvedMath record `OPG-46606`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. -/
def AreConsecutiveInTour {V E : Type*} {end₁ end₂ : E → V}
    (T : EulerTour end₁ end₂) (e₁ e₂ : E) : Prop :=
  ∃ i : Fin T.edges.length,
    (T.edges[i] = e₁ ∧ T.edges[nextPos T i] = e₂) ∨
    (T.edges[i] = e₂ ∧ T.edges[nextPos T i] = e₁)

/-- Conjecture (Sabidussi, OPG-46606): let `G` be a loopless eulerian
multigraph of minimum degree `4` with a prescribed eulerian tour `T`;
then the edges admit a decomposition into circuits (connected 2-regular
subgraphs, digons allowed) none of which contains two consecutive edges
of `T`.
Source: OPG-46606 (http://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_prescirbed_eulerian_tour).
UnsolvedMath record `OPG-46606`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. -/
def conjecture : Prop :=
  ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq E]
    (end₁ end₂ : E → V) (T : EulerTour end₁ end₂),
    (∀ e : E, end₁ e ≠ end₂ e) →
    (∀ v : V, Even (degreeWithin end₁ end₂ Finset.univ v)) →
    (∀ v : V, 4 ≤ degreeWithin end₁ end₂ Finset.univ v) →
    IsConnectedOnSupport end₁ end₂ Finset.univ →
    ∃ Cycles : Finset (Finset E),
      (∀ C ∈ Cycles, IsCircuit end₁ end₂ C) ∧
      (∀ C₁ ∈ Cycles, ∀ C₂ ∈ Cycles, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
      Finset.univ = Cycles.biUnion id ∧
      (∀ C ∈ Cycles, ∀ e₁ ∈ C, ∀ e₂ ∈ C, e₁ ≠ e₂ →
        ¬ AreConsecutiveInTour T e₁ e₂)

/--
Claimed to hold (unrefereed): The paper's theorem and the external Lean challenge statement cover this target
clause by clause. Loopless is an extra hypothesis here; endpoint-count degree equals half-edge
degree when there are no loops; vertex-connectivity on the support of a 2-regular edge set is
equivalent to edge-chain connectivity; exactly-once list coverage gives a pairwise-disjoint
Finset cover; consecutive-in-tour pairs (wraparound included) match. The proof is
machine-checked per the repository's CI/Comparator, though not rebuilt in this audit. Single
target, is claimed to hold. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: N. Ulyanov, Graph Puzzles III.1: A Proof of Sabidussi's
Compatibility Conjecture, arXiv:2607.13225v2, https://arxiv.org/abs/2607.13225;
gexahedron/graph-puzzles-lean, SabidussiChallenge.lean, theorem sabidussi_compatibility_ordinary
(commit 82fec6e),
https://github.com/gexahedron/graph-puzzles-lean/blob/82fec6e1cab396ec4a4a1b13aed75f0384920d8f/SabidussiChallenge.lean;
Open Problem Garden, Sabidussi compatibility,
https://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_prescirbed_eulerian_tour.
Moved from `OpenConjectures/GraphTheory/SabidussiEulerianDecomposition`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.SabidussiEulerianDecompositionWanted
