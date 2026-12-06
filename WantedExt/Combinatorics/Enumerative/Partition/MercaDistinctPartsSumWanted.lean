/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaSquareSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaTwiceSquareSum
public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsModEqTriangularEqNonnegCrank

/-!
# Merca's identities for sums of different parts (statements)

Statement-only targets from Cristina Ballantine, *Combinatorial Proofs of Merca's Identities
Involving the Sum of Different Parts Congruent to r Modulo m in All Partitions of n*,
INTEGERS 24 (2024), Article A15. The identity `sumDistinctPartsModEq_triangular_eq_nonnegCrank`
is proved in
`MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSumSumDistinctPartsModEqTriangularEqNonnegCrank`.
`a_{r,m}(n)` is `sumDistinctPartsModEq m r n` and `s_m(n)` is
`sumDistinctPartsMultAtLeast m n`; `p(k)` is `Fintype.card (Nat.Partition k)`. The paper's
infinite sums (all terms vanish at negative arguments) become finite sums over the indices
whose shifted argument is nonnegative. `q_odd(k)` is `(Nat.Partition.oddDistincts k).card`,
`q(k/2)` (zero for odd `k`) is `(Nat.Partition.distincts (k / 2)).card` for even `k`, and
`p_{e-o}(k)` is `∑_{μ ⊢ k} (-1)^{ℓ(μ)}`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Pentagonal sum of $s_m$ and nonnegative rank.** Let $m \ge 1$ and $n$ be natural numbers.
Write $s_m(k)$ for the sum of the different parts that appear at least $m$ times in partitions
of $k$, and $N(k)$ for the number of partitions of $k$ with nonnegative Dyson rank. Then
$$
\sum_{j \ge 0,\ j(3j+1)/2 \le n} (-1)^j s_m\bigl(n - j(3j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, N(n - mj).
$$

The paper says $m \ge 0$; the theorem assumes $m \ge 1$, since for $m = 0$ the condition
$mj \le n$ no longer bounds $j$ in the paper's sum.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 9 (i) (`integers-2024-A15-thm-9`). -/
public theorem_wanted sumDistinctPartsMultAtLeast_pentagonal_eq_nonnegRank (m n : ℕ)
    (hm : 0 < m) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (sumDistinctPartsMultAtLeast m (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) => 0 ≤ dysonRank μ).card : ℤ)

/-- **Pentagonal sum of $s_m$ and positive rank.** Let $m \ge 1$ and $n$ be natural numbers.
Write $s_m(k)$ for the sum of the different parts that appear at least $m$ times in partitions
of $k$, and $R(k)$ for the number of partitions of $k$ with positive Dyson rank. Then
$$
\sum_{j \ge 1,\ j(3j+1)/2 \le n} (-1)^{j+1} s_m\bigl(n - j(3j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, R(n - mj).
$$

The paper says $m \ge 0$; the theorem assumes $m \ge 1$, since for $m = 0$ the condition
$mj \le n$ no longer bounds $j$ in the paper's sum.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 9 (ii) (`integers-2024-A15-thm-9`). -/
public theorem_wanted sumDistinctPartsMultAtLeast_pentagonal_eq_posRank (m n : ℕ)
    (hm : 0 < m) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsMultAtLeast m (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) => 0 < dysonRank μ).card : ℤ)

/-- **Signed triangular sum of $s_m$ and nonnegative crank.** Let $m \ge 1$ and $n$ be natural
numbers. Write $s_m(k)$ for the sum of the different parts that appear at least $m$ times in
partitions of $k$, and $C(k)$ for the number of partitions of $k$ with nonnegative crank. Then
$$
\sum_{j \ge 0,\ j(j+1)/2 \le n} (-1)^j s_m\bigl(n - j(j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, C(n - mj).
$$

The paper says $m \ge 0$; the theorem assumes $m \ge 1$, since for $m = 0$ the condition
$mj \le n$ no longer bounds $j$ in the paper's sum. Part (ii) (with $D(k)$, positive crank) is
omitted: it is false for this crank ($m = 1$, $n = 2$: left side $s_1(1) = 1$, right
side $D(1) + 2 D(0) = 0$).

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 12 (i) (`integers-2024-A15-thm-12`). -/
public theorem_wanted sumDistinctPartsMultAtLeast_triangular_eq_nonnegCrank (m n : ℕ)
    (hm : 0 < m) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (sumDistinctPartsMultAtLeast m (n - j * (j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) =>
              0 ≤ partitionCrank μ).card : ℤ)

end

end MetaMathlibExt
