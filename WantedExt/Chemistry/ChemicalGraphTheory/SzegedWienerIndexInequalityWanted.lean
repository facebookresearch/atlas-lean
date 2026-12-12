/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem

For every connected graph the Szeged index is at least the Wiener index, with equality exactly
when every block of the graph is a complete graph; in particular the two coincide on trees.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Nonseparable vertex set.** A set `B` of vertices of a simple graph `G` is nonseparable if
the subgraph of `G` induced by `B` is connected (in particular `B` is nonempty) and has no cut
vertex of its own: whenever `B` has a vertex other than `x ∈ B`, deleting `x` leaves the induced
subgraph on `B \ {x}` connected. A single vertex and an edge `K₂` (a bridge) are nonseparable;
for at least three vertices this is `2`-connectivity of the induced subgraph. -/
def IsNonseparableVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  (G.induce B).Connected ∧ ∀ x ∈ B, (∃ y ∈ B, y ≠ x) → (G.induce (B \ {x})).Connected

/-- **Block.** A block of a simple graph `G` is a maximal connected subgraph without a cut
vertex of its own, bridges `K₂` included. Blocks are induced subgraphs, so a block is recorded
by its vertex set `B`: `B` is nonseparable (`IsNonseparableVertexSet`) and no strictly larger
vertex set is nonseparable.

Sources: S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*,
Applied Mathematics Letters 9(5) (1996) 45–49, https://doi.org/10.1016/0893-9659(96)00071-7. -/
def IsBlockVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  IsNonseparableVertexSet G B ∧
    ∀ B' : Set V, IsNonseparableVertexSet G B' → B ⊆ B' → B' = B

/-- **Klavžar–Rajapakse–Gutman Szeged–Wiener theorem.** Let `G` be a finite connected simple
graph on `Fin n` (so `n ≥ 1`) with path distance `d`. For an edge `e = uv` let
`n_u(e) = |{w : d(w, u) < d(w, v)}|` and `n_v(e) = |{w : d(w, v) < d(w, u)}|`, so vertices
equidistant from `u` and `v` are counted in neither. The Szeged index is
`Sz(G) = ∑_{uv ∈ E} n_u(e) n_v(e)` (`szegedIndexOfGraph G`) and the Wiener index is
`W(G) = ∑_{x < y} d(x, y)` over unordered pairs of distinct vertices
(`wienerIndex G Finset.univ`, the distance being taken in the subgraph induced by all vertices,
which is `G`).
Then `Sz(G) ≥ W(G)`, with equality if and only if every block of `G` (every maximal connected
subgraph without a cut vertex of its own, bridges `K₂` included; `IsBlockVertexSet`) is a
complete graph. For `n = 1` both sides are `0`.

Sources: S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*,
Applied Mathematics Letters 9(5) (1996) 45–49, https://doi.org/10.1016/0893-9659(96)00071-7;
A. A. Dobrynin, I. Gutman and G. Dömötör, *A Wiener-type graph invariant for some bipartite
graphs*, Applied Mathematics Letters 8 (1995) 57–62,
https://doi.org/10.1016/0893-9659(95)00067-z. -/
public theorem_wanted wienerIndex_le_szegedIndexOfGraph (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G Finset.univ ≤ szegedIndexOfGraph G ∧
      (szegedIndexOfGraph G = wienerIndex G Finset.univ ↔
        ∀ B : Set (Fin n), IsBlockVertexSet G B → ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)

/-- **Szeged and Wiener indices agree on trees.** Every block of a tree is a single edge `K₂`
(or, for `n = 1`, a single vertex), which is complete, so for every finite tree `T` on `Fin n`
the Szeged index `Sz(T) = ∑_{uv ∈ E} n_u n_v` equals the Wiener index
`W(T) = ∑_{x < y} d(x, y)`; this is the particular case of the Klavžar–Rajapakse–Gutman theorem
that recovers Wiener's edge-contribution formula.

Sources: S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*,
Applied Mathematics Letters 9(5) (1996) 45–49, https://doi.org/10.1016/0893-9659(96)00071-7. -/
public theorem_wanted szegedIndexOfGraph_eq_wienerIndex_of_isTree (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    szegedIndexOfGraph T = wienerIndex T Finset.univ

end WantedExt.Chemistry.ChemicalGraphTheory
