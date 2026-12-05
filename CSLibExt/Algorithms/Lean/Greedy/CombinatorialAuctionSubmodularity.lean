/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchyXOS
public import CSLibExt.Algorithms.Lean.Greedy.Submodularity

/-!
# XOS valuations from lattice submodularity

A normalized monotone valuation satisfying the union–intersection inequality has a supporting
nonnegative additive clause at each bundle. This formulation uses the lattice inequality from
the greedy-algorithm library and the XOS predicate from the auction library.

Source: Lehmann, Lehmann and Nisan, “Combinatorial auctions with decreasing marginal utilities”,
arXiv:cs/0202015v2, Theorem 6, item 3.
-/

public section

namespace Cslib.Algorithms.Lean.Submodularity

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-- If `v` is normalized, monotone and satisfies the union–intersection inequality, then each
bundle has a nonnegative additive clause bounded by `v` on every bundle and tight on that one. -/
theorem isXOS_of_union_inter_le {M : Type*} [DecidableEq M] {v : Finset M → ℝ}
    (he : v ∅ = 0) (hm : Monotone v)
    (hs : ∀ S T : Finset M, v (S ∪ T) + v (S ∩ T) ≤ v S + v T) : IsXOS v :=
  isXOS_of_diminishing_marginal he hm ((isSubmodular_iff_union_inter_le_and_marginal_sum v).1.2 hs)

end Cslib.Algorithms.Lean.Submodularity
