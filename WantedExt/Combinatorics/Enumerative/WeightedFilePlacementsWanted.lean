/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.LevelRookLevelFactorization
public import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactorization
public import MathlibExt.Combinatorics.Enumerative.LevelRookZoneFactors
public import MathlibExt.Combinatorics.Enumerative.RookNumberFactorization
public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements
public import MathlibExt.Combinatorics.Enumerative.TwoRookBlockCancellation

/-!
# Weighted file placements on singleton boards

Statements from Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24
(2024), Article A58. A Ferrers board is given by its weakly increasing list of column heights
`b = [b_1, …, b_n]`; cells are pairs `(column, row)`, both `0`-indexed, so column `i` holds the
rows `0, …, b_{i+1} - 1` and row `r` lies in level `r / m`. Polynomial identities are stated
for every integer `x`, which is equivalent for polynomials over `ℤ`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Weighted file numbers equal level rook numbers on singleton boards.** Let $m \ge 1$ and let
$B$ be a singleton board for $m$. Then for every $k \in \mathbb{N}$ the $k$-th $m$-weighted file
placement number of $B$ equals its $k$-th $m$-level rook number: $f_{k,m}(B) = r_{k,m}(B)$.

Equivalently, the $m$-weights of the file placements with $k$ cells that are not $m$-level rook
placements sum to $0$. The paper prints the corollary as the polynomial identity
$\sum_k f_{k,m}(B)\, x\downarrow_{n-k,m} = \sum_k r_{k,m}(B)\, x\downarrow_{n-k,m}$, where $n$ is
the number of columns and $x\downarrow_{j,m} = \prod_{i<j} (x - mi)$; it follows by summing, and the
paper derives it from this cancellation for each $k$.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Corollary 6 and the sentence before it (`integers-2024-A58-cor-6`). -/
public theorem_wanted weightedFileNumber_eq_levelRookNumber_of_singleton (m : ℕ) (hm : 1 ≤ m)
    (b : List ℕ) (hb : IsSingletonBoard m b) (k : ℕ) :
    weightedFileNumber m b k = (levelRookNumber m b k : ℤ)

end

end MetaMathlibExt
