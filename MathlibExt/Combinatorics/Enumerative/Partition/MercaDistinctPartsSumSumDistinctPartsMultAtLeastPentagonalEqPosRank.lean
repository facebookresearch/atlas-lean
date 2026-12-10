/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum
import Mathlib.Tactic.Ring

/-!
# Pentagonal sum of `s_m` and positive rank

This module proves `sumDistinctPartsMultAtLeast_pentagonal_eq_posRank`: the pentagonal sum of
`s_m` equals the positive-rank weighted sum. The sum of different parts divisible by `m` is
`m` times `s_m`, so the residue-class identity
`MetaMathlibExt.sumDistinctPartsModEq_pentagonal_eq_posRank` at `r = 0` is `m` times this
identity, and cancelling `m` gives it.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 9 (ii).
-/

namespace MetaMathlibExt

/-- The sum of different parts divisible by `m` is `m` times the sum of different parts that
appear at least `m` times. -/
private theorem sumDistinctPartsModEq_zero_eq (m k : ℕ) (hm : 0 < m) :
    sumDistinctPartsModEq m 0 k = m * sumDistinctPartsMultAtLeast m k := by
  rw [sumDistinctPartsModEq_eq_sum_partition m 0 k hm,
    sumDistinctPartsMultAtLeast_eq_sum_partition m k hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change m * j * Fintype.card (Nat.Partition (k - m * j)) = _
  ring

/-- Multiplying the pentagonal sum of `s_m` by `m` gives the pentagonal sum of the sums of
different parts divisible by `m`. -/
private theorem mul_pentagonal_sum_eq (m n : ℕ) (hm : 0 < m) :
    (m : ℤ) * ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsMultAtLeast m (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsModEq m 0 (n - j * (3 * j + 1) / 2) : ℤ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sumDistinctPartsModEq_zero_eq m _ hm]
  push_cast
  ring

/-- Multiplying the weighted positive-rank sum by `m` moves the factor into each weight. -/
private theorem mul_posRank_sum_eq (m n : ℕ) :
    (m : ℤ) * ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
        (j : ℤ) *
          ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) => 0 < dysonRank μ).card : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
        ((m * j : ℕ) : ℤ) *
          ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) => 0 < dysonRank μ).card : ℤ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

@[expose] public section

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
public theorem sumDistinctPartsMultAtLeast_pentagonal_eq_posRank (m n : ℕ)
    (hm : 0 < m) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsMultAtLeast m (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) => 0 < dysonRank μ).card : ℤ)
    := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  exact mul_left_cancel₀ hm' ((mul_pentagonal_sum_eq m n hm).trans
    ((sumDistinctPartsModEq_pentagonal_eq_posRank m 0 n hm).trans (mul_posRank_sum_eq m n).symm))

end

end MetaMathlibExt
