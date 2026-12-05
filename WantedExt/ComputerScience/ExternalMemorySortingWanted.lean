/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.ExternalMemory.SortingPolicy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Single-disk sorting complexity

The scale uses real division and `1 +` inside both logarithms, including when the memory
holds only one block. The lower bound for an algorithm which knows actual ranks, rather
than only comparisons, is capped by the cost of moving individual records. The comparison
assumption matters when discovering the order is asymptotically harder than this routing.
-/

public section

namespace Cslib.Algorithms.ExternalMemory

/-- The single-disk sorting scale for a file of `N` records with `M` internal slots and width `B`.
It is independent of the logarithm base. -/
noncomputable def sortingScale (C : Config) : ℝ :=
  ((C.records : ℝ) / C.block) * Real.log (1 + (C.records : ℝ) / C.block) /
    Real.log (1 + (C.memory : ℝ) / C.block)

/-- **I/O complexity of sorting indivisible records on one disk.** Uniformly for growing file
sizes, a single policy per configuration sorts all permutations using comparisons at worst-case
cost at most a constant times the sorting scale. Conversely, every such comparison policy has
uniform-average cost at least a constant times that scale. Even a policy that observes absolute
ranks has average cost at least a constant times the smaller of the file size and the scale.
The comparison policy needs two record slots to compare distinct records. Costs count completed
block transfers, not internal steps. Source: Aggarwal and Vitter, *The Input/Output Complexity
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

end Cslib.Algorithms.ExternalMemory
