/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.ExternalMemory.SortingPolicy

/-!
# Single-disk sorting complexity

The scale uses real division and `1 +` inside both logarithms, including when the memory
holds only one block. The lower bound for an algorithm which knows actual ranks, rather
than only comparisons, is capped by the cost of moving individual records. The comparison
assumption matters when discovering the order is asymptotically harder than this routing.
-/

public section

namespace Cslib.Algorithms.Lean.ExternalMemory

/-- **I/O complexity of sorting indivisible records on one disk.** Let
`S = sortingScale C = (N / B) · log(1 + N / B) / log(1 + M / B)`, where `N = C.records`,
`M = C.memory` and `B = C.block`. There are `lo, hi > 0` and `N₀` such that, for every
configuration with `N ≥ N₀` and `M ≥ 2`: (1) some comparison policy sorts every permutation of
`N` distinct ranks at worst-case cost at most `hi · S`; (2) every comparison policy that sorts
every permutation has average cost at least `lo · S`; (3) every policy that observes ranks and
sorts every permutation has average cost at least `lo · min(N, S)`. Costs count completed block
transfers, not internal steps; the comparison policy of (1) needs two record slots to compare
distinct records. Source: Aggarwal and Vitter, *The Input/Output Complexity
of Sorting and Related Problems*, Theorem 3.1 with `P = 1` and the permuting lower bound (3.4).
The bound with absolute ranks suffices for the full lower rate whenever the scale is `O(N)`;
when `B log(1+M/B) = o(log(1+N/B))`, comparison sorting can require asymptotically more than
routing the records with their ranks known. -/
theorem_wanted sorting_io_bounds :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∃ N₀ : ℕ, ∀ C : Config,
      N₀ ≤ C.records → 2 ≤ C.memory →
      (∃ p cost, SortsAtCost C (comparisons C) p cost ∧ worst C cost ≤ hi * sortingScale C) ∧
      (∀ p cost, SortsAtCost C (comparisons C) p cost → lo * sortingScale C ≤ average C cost) ∧
      (∀ p cost, SortsAtCost C id p cost →
        lo * min (C.records : ℝ) (sortingScale C) ≤ average C cost)

end Cslib.Algorithms.Lean.ExternalMemory
