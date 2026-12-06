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

`submodular_xos_subadditive` states, over a finite ground set, that a normalized monotone set
function with diminishing returns (`MaxNTimesCoverage.IsSubmodular`) is the maximum of a finite
nonempty family of nonnegative additive functions, and that such a maximum is monotone and
subadditive. It is the auction library's `isXOS_of_diminishing_marginal`, `isXOS_iff_eq_sup'`,
`IsXOS.monotone` and `IsXOS.subadditive`, stated with the coverage library's submodularity.

Source: Lehmann, Lehmann and Nisan, “Combinatorial auctions with decreasing marginal utilities”,
arXiv:cs/0202015v2, Theorem 6, items 3 and 4.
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

/-- **Submodular set functions are XOS, and XOS set functions are monotone and subadditive.**
Let `A` be a finite type and `f` a real function on the finite subsets of `A`.

1. If `f ∅ = 0` and `f` is monotone and submodular, `f (insert x T) - f T ≤ f (insert x S) - f S`
   whenever `S ⊆ T` and `x ∉ T` (`MaxNTimesCoverage.IsSubmodular`), then `f` is the maximum of a
   finite nonempty family `W` of nonnegative additive functions: `f S = max_{a ∈ W} ∑_{x ∈ S} a x`
   for every `S`.
2. If `f` is the maximum of such a family, then `f` is monotone and subadditive:
   `f (S ∪ T) ≤ f S + f T` for all `S` and `T`.

Lehmann, Lehmann and Nisan's version (Theorem 6, items 3 and 4): for valuations, normalized
monotone functions from bundles to the nonnegative reals (Definition 1), every submodular
valuation is XOS and every XOS valuation is complement-free.

Source: B. Lehmann, D. Lehmann and N. Nisan, “Combinatorial auctions with decreasing marginal
utilities”, Games and Economic Behavior 55(2) (2006), numbering of arXiv:cs/0202015v2 (the version
read): Definitions 1, 4 and 5, §3.2 item 5, and Theorem 6, items 3 and 4; P. Dütting, T. Ezra,
M. Feldman and T. Kesselheim, “Multi-agent contracts”, STOC 2023, numbering of arXiv:2211.05434v2
(the version read): Section 2, the classes of reward functions. The monotonicity in 2 is derived
here. -/
theorem submodular_xos_subadditive {A : Type*} [Finite A] [DecidableEq A] {f : Finset A → ℝ} :
    (f ∅ = 0 → Monotone f → MaxNTimesCoverage.IsSubmodular f →
      ∃ (W : Finset (A → ℝ)) (hW : W.Nonempty), (∀ a ∈ W, ∀ x, 0 ≤ a x) ∧
        ∀ S, f S = W.sup' hW fun a => ∑ x ∈ S, a x) ∧
    ((∃ (W : Finset (A → ℝ)) (hW : W.Nonempty), (∀ a ∈ W, ∀ x, 0 ≤ a x) ∧
        ∀ S, f S = W.sup' hW fun a => ∑ x ∈ S, a x) →
      Monotone f ∧ ∀ S T, f (S ∪ T) ≤ f S + f T) :=
  ⟨fun h0 hm hs => isXOS_iff_eq_sup'.1 (isXOS_of_diminishing_marginal h0 hm hs),
    fun h => ⟨(isXOS_iff_eq_sup'.2 h).monotone, (isXOS_iff_eq_sup'.2 h).subadditive⟩⟩

end Cslib.Algorithms.Lean.Submodularity
