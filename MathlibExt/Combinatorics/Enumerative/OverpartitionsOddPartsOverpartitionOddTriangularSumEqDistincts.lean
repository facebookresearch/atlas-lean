/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.DistinctPartsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum

/-!
# Overpartitions into odd parts and partitions into distinct parts

The signed triangular sum of odd-part overpartition counts equals the signed pentagonal
sum of distinct-part partition counts. Both sums equal the triangular-number indicator,
by the existing triangular and distinct-part pentagonal recurrences.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 14 (`integers-2026-A60-thm-14`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Overpartitions into odd parts and partitions into distinct parts.** Write $\mathrm{po}(m)$
for the number of overpartitions of $m$ into odd parts and $\mathrm{pd}(m)$ for the number of
partitions of $m$ into distinct parts. For every natural number $n$,
$\sum_{k \ge 0,\ k(k+1)/2 \le n} (-1)^{\lceil k/2 \rceil} \, \mathrm{po}(n - k(k+1)/2) =
\sum_{k \in \mathbb{Z},\ k(3k+1) \le n} (-1)^k \, \mathrm{pd}(n - k(3k+1))$.

The sum on the left runs over $k \ge 0$ only. Taken over all integers $k$ it would double, since
$k$ and $-1 - k$ give the same term, and the identity would fail at $n = 0$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 14 (`integers-2026-A60-thm-14`). -/
public theorem overpartitionOdd_triangular_sum_eq_distincts (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        (-1 : ℤ) ^ ((k + 1) / 2) * (overpartitionOddPartsCount (n - k * (k + 1) / 2) : ℤ)
      = ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
          (-1 : ℤ) ^ k.natAbs
            * ((Nat.Partition.distincts (n - (k * (3 * k + 1)).toNat)).card : ℤ) := by
  exact (overpartitionOdd_triangular_recurrence n).trans (distincts_pentagonal_recurrence n).symm

end

end MetaMathlibExt
