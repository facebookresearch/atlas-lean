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

/-- **Weights cancel on a block with two rooks in the chosen level.** Let $m \ge 2$, let $B$ be a
singleton board for $m$, with rows numbered from $0$ and row $r$ in level $\lfloor r/m \rfloor$,
and let $F_0$ be a file placement on $B$. Let $l$ be the chosen level of $F_0$ (among the levels
holding at least two cells of $F_0$, one holding the fewest, the lowest on ties) and $c_0$ the
leftmost cell of $F_0$ in level $l$, and suppose that level $l$ holds exactly two cells of $F_0$.
Then the $m$-weights $\operatorname{wt}_m(F)$ of the file placements $F$ in the block $P(F_0)$
sum to $0$, where $P(F_0)$ consists of the file placements on $B$ that agree with $F_0$ outside
level $l$, use the same columns as $F_0$ inside level $l$, and contain $c_0$.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Lemma 8 (`integers-2024-A58-lem-8`). -/
public theorem_wanted sum_filePlacementWeight_block_of_two (m : ℕ) (hm : 2 ≤ m) (b : List ℕ)
    (hb : IsSingletonBoard m b) (F₀ : Finset (ℕ × ℕ)) (hF₀ : F₀ ∈ filePlacements b)
    (l : ℕ) (c₀ : ℕ × ℕ) (hl : IsChosenLevelAndLeftmost m F₀ l c₀)
    (h2 : (F₀.filter fun c => c.2 / m = l).card = 2) :
    ∑ F ∈ filePlacementBlock m b F₀ l c₀, filePlacementWeight m F = 0

end

end MetaMathlibExt
