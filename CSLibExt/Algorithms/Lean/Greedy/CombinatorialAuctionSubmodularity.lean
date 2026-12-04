/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchy
public import CSLibExt.Algorithms.Lean.Greedy.Submodularity

/-!
# Submodular objectives and bundle valuations

The diminishing-returns predicate used for coverage algorithms applies to gross substitutes,
and its normalized monotone instances admit XOS representations. This bridge sits above both
libraries: the auction mathematics does not import an algorithm library.

Sources: Blumrosen and Nisan, *Algorithmic Game Theory* (2007), Exercise 11.6;
Lehmann, Lehmann and Nisan, arXiv:cs/0202015v2, Theorem 6.
-/

public section

namespace Cslib.Algorithms.Lean.Submodularity

open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
open MaxNTimesCoverage

/-- **Submodular coverage objectives from gross substitutes.** The same diminishing-returns
predicate used by the greedy algorithms holds for monotone gross-substitutes valuations. -/
theorem isSubmodular_of_grossSubstitutes {M : Type*} [Fintype M] [DecidableEq M]
    {v : Finset M → ℝ} (hg : IsGrossSubstitutes v) (hm : Monotone v) : IsSubmodular v :=
  fun _ _ _ hST hj => hg.diminishing_marginal hm hST hj

/-- **Supporting additive clauses from a lattice-submodular objective.** A normalized monotone
valuation satisfying the union–intersection inequality is XOS. This uses the existing
algorithm library's equivalence between the lattice and marginal forms. -/
theorem isXOS_of_union_inter_le {M : Type*} [DecidableEq M] {v : Finset M → ℝ}
    (he : v ∅ = 0) (hm : Monotone v)
    (hs : ∀ S T : Finset M, v (S ∪ T) + v (S ∩ T) ≤ v S + v T) : IsXOS v :=
  isXOS_of_diminishing_marginal he hm ((isSubmodular_iff_union_inter_le_and_marginal_sum v).1.2 hs)

end Cslib.Algorithms.Lean.Submodularity
