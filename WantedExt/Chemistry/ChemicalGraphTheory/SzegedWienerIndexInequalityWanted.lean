/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem

For every connected graph the Szeged index is at least the Wiener index, with equality exactly
when every block of the graph is a complete graph; in particular the two indices coincide on
trees.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Nonseparable vertex set.** A set $B$ of vertices of a simple graph $G$ is nonseparable if
the subgraph of $G$ induced by $B$ is connected, which in particular makes $B$ nonempty, and has
no cut vertex of its own: whenever $B$ has a vertex other than $x \in B$, the subgraph induced by
$B \setminus \{x\}$ is connected. A single vertex and the two ends of an edge are nonseparable;
for at least three vertices this is $2$-connectivity of the induced subgraph.

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64), which
defines blocks as the maximal connected subgraphs that have no cut vertex of their own; the
condition here is the one before maximality, for induced subgraphs. -/
def IsNonseparableVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  (G.induce B).Connected ∧ ∀ x ∈ B, (∃ y ∈ B, y ≠ x) → (G.induce (B \ {x})).Connected

/-- **Block.** A block of a simple graph $G$ is a maximal connected subgraph that has no cut
vertex of its own; single edges and isolated vertices can be blocks. Blocks are induced subgraphs,
so a block is recorded by its vertex set $B$: $B$ is nonseparable and no strictly larger vertex
set is nonseparable.

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64). -/
def IsBlockVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  IsNonseparableVertexSet G B ∧
    ∀ B' : Set V, IsNonseparableVertexSet G B' → B ⊆ B' → B' = B

/-- **Klavžar–Rajapakse–Gutman Szeged–Wiener theorem.** Let $G$ be a finite connected simple
graph on the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with path distance $d$. For an
edge $uv$ let $n_u(uv)$ be the number of vertices $w$ with $d(w, u) < d(w, v)$, so that vertices
at equal distance from $u$ and $v$ are counted in neither $n_u(uv)$ nor $n_v(uv)$. Then the
Szeged index $\operatorname{Sz}(G) = \sum_{uv \in E(G)} n_u(uv)\, n_v(uv)$ and the Wiener index
$W(G) = \sum_{\{x, y\}} d(x, y)$, the sum over unordered pairs of distinct vertices, satisfy
$\operatorname{Sz}(G) \ge W(G)$, with equality if and only if every block of $G$ is a complete
graph.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 11, p. 345), crediting the inequality to S. Klavžar, A. Rajapakse and I. Gutman and
the characterization of equality to A. A. Dobrynin and I. Gutman; S. Klavžar, A. Rajapakse and
I. Gutman, *The Szeged and the Wiener index of graphs*, Applied Mathematics Letters 9(5) (1996)
45–49, https://doi.org/10.1016/0893-9659(96)00071-7 (not read; unverified); A. A. Dobrynin and
I. Gutman, *Solving a problem connected with distances in graphs*, Graph Theory Notes of New
York 28 (1995) 21–23 (not read; unverified). -/
public theorem_wanted wienerIndex_le_szegedIndexOfGraph (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G Finset.univ ≤ szegedIndexOfGraph G ∧
      (szegedIndexOfGraph G = wienerIndex G Finset.univ ↔
        ∀ B : Set (Fin n), IsBlockVertexSet G B → ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)

/-- **Szeged and Wiener indices agree on trees.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, the Szeged index $\operatorname{Sz}(T)$ equals the Wiener index $W(T)$.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 2, p. 329). -/
public theorem_wanted szegedIndexOfGraph_eq_wienerIndex_of_isTree (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    szegedIndexOfGraph T = wienerIndex T Finset.univ

end WantedExt.Chemistry.ChemicalGraphTheory
