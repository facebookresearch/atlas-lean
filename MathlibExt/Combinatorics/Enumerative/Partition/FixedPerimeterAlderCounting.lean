/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderIdentity

/-!
# Fixed perimeter partition count decompositions

The total count of $d$-distinct partitions can be summed by length, and the total count of
partitions into the two residue classes can be summed by largest part. Neither decomposition
needs positivity assumptions on the parameters; at perimeter zero both sums are empty.

## References

* Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type
  Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102,
  pp. 1–17, Section 3, p. 9 and Section 4.2, pp. 12–13.
* `MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderIdentity`,
  `MetaMathlibExt.card_filter_eq_sum_by_length` (the shared length-fiber decomposition).
-/

open scoped BigOperators

namespace MetaMathlibExt

/-- **Sum of distinct-part counts by length.** For natural numbers $d$, $a$ and $n$, the
$d$-distinct partitions of perimeter $n$ with parts at least $a$ are counted by summing the
arm/leg counts for largest part $n-j$ and length $j+1$ over $0 \le j < n$. -/
public theorem perimeterDistinctCount_eq_sum_armLegCount (d a n : ℕ) :
    perimeterDistinctCount d a n =
      ∑ j ∈ Finset.range n, perimeterDistinctArmLegCount d a (n - j) (j + 1) := by
  rw [perimeterDistinctCount, card_filter_eq_sum_by_length]
  rfl

/-- **Sum of two-residue counts by largest part.** For natural numbers $d$, $a$ and $n$, the
partitions of perimeter $n$ into parts congruent to $a$ or $-a$ modulo $d+3$ are counted by summing
the arm/leg counts for largest part $m$ and length $n+1-m$ over $1 \le m \le n$. -/
public theorem perimeterPMResidueCount_eq_sum_armLegCount (d a n : ℕ) :
    perimeterPMResidueCount d a n =
      ∑ m ∈ Finset.Icc 1 n, perimeterPMResidueArmLegCount d a m (n + 1 - m) := by
  rw [perimeterPMResidueCount, card_filter_eq_sum_by_length]
  change (∑ j ∈ Finset.range n, perimeterPMResidueArmLegCount d a (n - j) (j + 1)) = _
  refine Finset.sum_nbij' (n - ·) (n - ·) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr (by omega)
  · intro m hm
    have := Finset.mem_Icc.mp hm
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have := Finset.mem_range.mp hj
    omega
  · intro m hm
    have := Finset.mem_Icc.mp hm
    omega
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [show n + 1 - (n - j) = j + 1 by omega]

end MetaMathlibExt
