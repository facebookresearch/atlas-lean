/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SumOfElementOrders
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

open scoped BigOperators

namespace MathlibExt.GroupTheory.CyclicSumOfElementOrdersWanted

/-- **Divisor formula for the sum of element orders of a cyclic group.** For a finite cyclic
group `G` of positive order `n`, the sum of its element orders is
`∑ d ∈ n.divisors, d * Nat.totient d`. The finite cyclic group hypotheses are those of
`IsCyclic.card_orderOf_eq_totient`; the formula includes `n = 1`.

Source: the ATLAS page *Divisor formula for the sum of element orders of a cyclic group*,
obtained by weighting Mathlib's `IsCyclic.card_orderOf_eq_totient` by the element order:
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L155.
For the invariant, see Amiri, Jafarian Amiri and Isaacs, *Sums of Element Orders in Finite Groups*,
introduction, p. 2978, https://doi.org/10.1080/00927870802502530. -/
public theorem_wanted sum_of_element_orders_eq_sum_divisors
    (G : Type*) [Group G] [Fintype G] [IsCyclic G]
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card G = n) :
    Group.sumOfElementOrders G = ∑ d ∈ n.divisors, d * Nat.totient d

end MathlibExt.GroupTheory.CyclicSumOfElementOrdersWanted
