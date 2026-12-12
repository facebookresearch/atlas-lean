/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.RankWidthCliqueWidth
public import MathlibExt.Combinatorics.SimpleGraph.RankWidthVertexMinor
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
public import MathlibExt.Combinatorics.Graph.RankWidthHasRankWidthAtMost
public import MathlibExt.Combinatorics.Graph.RankWidthHasRankWidthAtMostSucc

/-!
# Rank-width: wanted theorems

Central theorem on rank-width whose proof is deferred: the excluded vertex-minor theorem. The bound
of rank-width by tree-width is proved in
`MathlibExt.Combinatorics.Graph.RankWidthHasRankWidthAtMostSucc`, the upper bound on rank-width in
terms of clique-width (Oum–Seymour) is in
`MathlibExt.Combinatorics.Graph.RankWidthHasRankWidthAtMost`,
and vertex-minor monotonicity is in `MathlibExt.Combinatorics.SimpleGraph.RankWidthVertexMinor`.

## References

* S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100
  (author's revised preprint of 18 April 2005).
* S. Oum and P. Seymour, *Approximating clique-width and branch-width*, J. Combin. Theory
  Ser. B 96 (2006) 514–528 (author's preprint of 20 October 2004).
* S. Oum, *Rank-width: algorithmic and structural results*, Discrete Appl. Math. 231 (2017)
  15–24, arXiv:1601.03800v2.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Excluded vertex-minors for bounded rank-width (Oum).** For `k ≥ 1`, a finite graph `G` has
rank-width at most `k` if and only if every vertex-minor of `G` with at most `(6 ^ (k + 1) - 1) / 5`
vertices has rank-width at most `k`. Equivalently, the class of graphs of rank-width at most `k`
is characterised by excluded vertex-minors with at most `(6 ^ (k + 1) - 1) / 5` vertices, so there
are finitely many excluded vertex-minors (Oum, *Rank-width and vertex-minors*, J. Combin. Theory
Ser. B 95 (2005), Theorem 5.4 and Corollary 5.5 in the author's revised preprint; Theorem 5.4
bounds the size of a graph of rank-width greater than `k` all of whose proper pivot-minors have
rank-width at most `k`). -/
theorem_wanted hasRankWidthAtMost_iff_forall_isVertexMinor (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) :
    G.HasRankWidthAtMost k ↔ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      n ≤ (6 ^ (k + 1) - 1) / 5 → H.IsVertexMinor G → H.HasRankWidthAtMost k

end SimpleGraph
