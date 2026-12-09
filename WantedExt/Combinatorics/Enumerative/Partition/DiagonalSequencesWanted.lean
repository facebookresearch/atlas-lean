/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
public import MathlibExt.Combinatorics.Enumerative.Partition.VnArrangementCount
public import MathlibExt.Combinatorics.Enumerative.Partition.VnArrangementCountConsecutive
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Int.Interval
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalMaxPartitionSpec
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassOfTruncate
public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesDiagonalClassClassificationCardLeThree

/-!
# Diagonal sequences of integer partitions

Statements from Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer
Partitions*, INTEGERS 25 (2025), Article A60 (arXiv:2412.06856).

For a partition `α = (α₁ ≥ α₂ ≥ ⋯ ≥ α_t)` the diagonal sequence is `δ(α) = (d_k)_{k ≥ 1}` with
`d_k = |{i | 1 ≤ i ≤ k, α_i + i - 1 ≥ k}|`, the number of cells of the Young diagram on the
`k`-th upper-right to lower-left diagonal. Partitions are `Nat.Partition n`; a diagonal sequence
is a function `ℕ → ℕ` with the paper's indexing `d_1, d_2, …` and the value `0` at index `0`.
`[d]` is the set of partitions with diagonal sequence `d`. The definitions follow the arXiv
version of the paper (Definition (1.1), Proposition 2.3, Section 4).
-/

namespace MetaMathlibExt

@[expose] public section


/-- **Existence and uniqueness of the diagonal normal form.** Write $v^{(m)}$ for $m$ copies of
$v$. For every partition $\alpha$ of $n \ge 1$ there are an integer $q > 0$ and natural numbers
$s_1, \dots, s_q$ such that the diagonal sequence of $\alpha$, indexed from $0$, is
$(0, 1, 2, \dots, q, q^{(s_q)}, (q-1)^{(s_{q-1})}, \dots, 1^{(s_1)}, 0, 0, \dots)$ and
$q(q+1)/2 + \sum_{k=1}^{q} k s_k = n$. Moreover $q$ and $s_1, \dots, s_q$ are unique: if
$q' > 0$ and $s'_1, \dots, s'_{q'}$ give the same diagonal sequence, then $q' = q$ and
$s'_k = s_k$ for $1 \le k \le q$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 1. -/
public theorem_wanted exists_unique_diagonalNormalForm {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) :
    ∃ q, 0 < q ∧ ∃ s : ℕ → ℕ,
      diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s) ∧
      q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = n ∧
      ∀ q' (s' : ℕ → ℕ), 0 < q' →
        diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q' s') →
        q' = q ∧ ∀ k ∈ Finset.Icc 1 q, s' k = s k

/-- **Partitions in a diagonal class with more parts than the initial staircase.** Let $\alpha$
be a partition of $n$ with diagonal sequence $\delta(\alpha) = (d_j)_{j \ge 1}$, set $d_0 = 0$,
and let $q, L \ge 0$ be integers with $d_j = j$ for all $1 \le j \le q$, $d_{q+1} \ne q + 1$,
$d_L \ne 0$ and $d_{L+1} = 0$. Put $b_i = \max(d_i - d_{i+1}, 0)$. Then for every $k > q$ the
number of partitions of $n$ with exactly $k$ parts whose diagonal sequence equals
$\delta(\alpha)$ is
$$\binom{b_{k-1} + b_k}{b_{k-1} + 1} \prod_{i=q}^{k-2} \binom{b_i + b_{i+1} + 1}{b_i + 1}
\prod_{i=k}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$

For $k > L$ both sides are $0$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 9. -/
public theorem_wanted card_diagonalClass_filter_card_parts_eq_of_lt {n : ℕ}
    (p : Nat.Partition n) (q L k : ℕ)
    (hq : ∀ j ∈ Finset.Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) (hk : q < k) :
    ((diagonalClass p).filter fun β => β.parts.card = k).card =
      ((diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k) +
            (diagonalSequence p.parts k - diagonalSequence p.parts (k + 1))).choose
          (diagonalSequence p.parts (k - 1) - diagonalSequence p.parts k + 1) *
        (∏ i ∈ Finset.Ico q (k - 1),
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2)) + 1).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1) + 1)) *
        ∏ i ∈ Finset.Ico k L,
          ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
              (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2))).choose
            (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1))

end

end MetaMathlibExt
