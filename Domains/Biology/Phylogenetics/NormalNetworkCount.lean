/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.NormalNetworkCount.Assembly

/-!
# Explicit counts of normal networks with one, two or three reticulations

This module proves
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.vertexLabelledNormalCount_eq`,
the closed forms of Fuchs, Gittenberger and Mansouri for the numbers $N_{k,2n+1}$ of
vertex-labelled normal networks with $k = 1, 2, 3$ reticulation vertices.

## Implementation notes

The proof is derived here; it reorganises into blocks the skeleton-and-pointer method that
the paper's Sections 3–5 summarise from the authors' earlier paper, "Counting phylogenetic
networks with few reticulation vertices: tree-child and normal networks", Australasian Journal
of Combinatorics 73 (2019), 385–423, which is not read here.
Choose an index for each reticulation $r_i$ and one of its parents as its tree parent $p_i$; the
other parent is its pointer parent $g_i$. Deleting the edges into the reticulations cuts the
network into the root block and one block below each reticulation; each block is a
vertex-labelled Motzkin tree whose unary vertices are the $p_i$ and $g_i$ placed in it
(`NormalNetworkCount.Decorated`). The network is acyclic exactly when the graph of blocks is,
and it is then normal exactly when no $p_i$ or $g_i$ lies above certain marks of its own block,
so $2^k k!$ times the exponential generating function of $N_{k,n}$ is a sum, over the acyclic
placements of the $2k$ marks, of products of series of marked trees (`egf_normal`). These series
satisfy a recursion over subsets of marks (`NormalNetworkCount.MarkedTree`); for $k = 1, 2, 3$
there are $1$, $7$ and $142$ acyclic placements, and the sums evaluate to the generating
functions of the paper's Theorem 2 (`NormalNetworkCount.EvalK1`, `EvalK2`, `EvalK3`, whose
case lists are generated). Their odd coefficients are the stated closed forms
(`NormalNetworkCount.Coefficients`).

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
  Theorem 2 (the generating functions), Theorem 4 and Eq. (6) (the closed forms), Sections 3–5
  (the skeleton method and its corrected case analysis for $k = 2, 3$).
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

/-- **Explicit counts of normal networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (6) with Theorem 4). With the same shape as for tree-child
networks, $\tilde r_1^{[N]}(n) = n + 2$ and $\tilde p_1^{[N]}(n) = \tfrac32$;
$\tilde r_2^{[N]}(n) = \frac{n(3n-7)(n^2+9n-4)}{3(2n-1)}$ and
$\tilde p_2^{[N]}(n) = \tfrac12 (n+1)(3n-7)$;
$\tilde r_3^{[N]}(n) = \frac{n(n-1)(n^4 + 15n^3 - 158n^2 + 324n + 40)}{3(2n-1)}$ and
$\tilde p_3^{[N]}(n) = \tfrac{1}{192}(144n^4 - 751n^3 - 1089n^2 + 9106n - 7080)$, for $n \ge 1$
when $k = 1, 2$ and $n \ge 2$ when $k = 3$: at $n = 1$ the $k = 3$ right-hand side is
$-\tfrac{55}{16}\cdot 3!$ rather than the count $0$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (6) and Theorem 4; the range of $n$ is derived here from the generating functions of
Theorem 2. -/
theorem vertexLabelledNormalCount_eq (n : ℕ) (hn : 1 ≤ n) :
    ((vertexLabelledNormalCount 1 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * (n + 2) - 2 ^ n * (3 / 2))) ∧
    ((vertexLabelledNormalCount 2 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (3 * n - 7) * (n ^ 2 + 9 * n - 4)) / (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 2) * (n + 1) * (3 * n - 7)))) ∧
    (2 ≤ n →
      (vertexLabelledNormalCount 3 (2 * n + 1) : ℚ) =
        (2 * n + 1).factorial *
          ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
              ((n * (n - 1) * (n ^ 4 + 15 * n ^ 3 - 158 * n ^ 2 + 324 * n + 40)) /
                (3 * (2 * n - 1))) -
            2 ^ n * ((1 / 192) *
              (144 * n ^ 4 - 751 * n ^ 3 - 1089 * n ^ 2 + 9106 * n - 7080)))) :=
  ⟨normalCount_one n hn, normalCount_two n hn, fun h => normalCount_three n h⟩

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
