/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace WantedExt.GraphTheory.UniqueNeighborExpansion

/-- **Unique-neighbour lemma for bipartite vertex expanders.** For a finite simple graph
with decidable adjacency and disjoint bipartition parts `L` and `R`, let `N(S)` be the right
vertices adjacent to at least one vertex of `S`, and `U(S)` those adjacent to exactly one.
Vertices outside the two parts may be isolated; they are not counted. Write `n = L.card`.

If every left degree equals `c`, `γ ≥ 0`, `ε < 1/2`, and every left subset of size at most
`γ n` expands by `c (1 - ε)`, then every such subset has at least `c (1 - 2 ε) |S|`
unique neighbours. The cutoff and expansion bounds are interpreted over the reals.

Sources: V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory*, draft of
26 August 2025, §11.3.1, Lemma 11.3.4, with Definitions 11.2.2 and 11.3.3;
M. Sipser and D. A. Spielman, *Expander Codes*, IEEE Transactions on Information Theory
42(6) (1996), pp. 1710–1722. -/
public theorem_wanted uniqueNeighborExpansion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L R : Finset V)
    (hb : G.IsBipartiteWith (L : Set V) (R : Set V)) (c : ℕ) :
    let d (S : Finset V) (v : V) := (S.bipartiteBelow G.Adj v).card
    let N (S : Finset V) := R.filter (fun v => 0 < d S v)
    let U (S : Finset V) := R.filter (fun v => d S v = 1)
    ∀ (hreg : ∀ v ∈ L, G.degree v = c) (γ ε : ℝ) (hγ : 0 ≤ γ) (hε : ε < 1 / 2)
        (hexp : ∀ (T : Finset V) (hTL : T ⊆ L) (hT : (T.card : ℝ) ≤ γ * L.card),
          (c : ℝ) * (1 - ε) * T.card ≤ (N T).card)
        (S : Finset V) (hSL : S ⊆ L) (hS : (S.card : ℝ) ≤ γ * L.card),
      (c : ℝ) * (1 - 2 * ε) * S.card ≤ (U S).card

end WantedExt.GraphTheory.UniqueNeighborExpansion
