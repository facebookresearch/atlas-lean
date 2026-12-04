/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Unit-demand welfare is weighted bipartite matching

A *unit-demand* bidder with item weights `w : M → ℝ` values a bundle `S` at its best single item,
with an outside option worth `0`: `v(S) = max (0, max_{j ∈ S} w j)`, so `v(∅) = 0` and `v` is
monotone. Weights may be zero or negative, and a bidder may receive the empty bundle.

A *matching* of bidders to items is an allocation that gives each bidder at most one item and
each item to at most one bidder. Its weight is the sum of the weights of the matched pairs.

## Main results

* `exists_isMatching_subset_eq`: every feasible (pairwise disjoint, not necessarily covering)
  allocation can be thinned to a matching, keeping from each bundle one best item when that
  item has positive weight, whose weight equals the unit-demand welfare of the allocation.
* `matchingWeight_le_unitDemandWelfare`: conversely a matching is itself a feasible allocation,
  and its unit-demand welfare is at least its weight; equality holds when the matched weights are
  nonnegative (`matchingWeight_eq_unitDemandWelfare`).
* `isGreatest_unitDemandWelfare_iff`, `exists_isGreatest_unitDemandWelfare`: the maximum
  unit-demand welfare over feasible allocations exists and equals the maximum weight of a
  matching.

## References

* Blumrosen and Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory* (2007),
  Definition 11.17 and §11.7.1.
* T. Roughgarden, CS364A lecture notes, Stanford, Fall 2013, Lecture 8, §§1–2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

variable {ι M : Type*}

/-! ### Unit-demand valuations -/

/-- **Unit-demand valuation.** The value of a bundle is the largest weight of one of its items,
or `0` (the outside option) if that is larger, in particular for the empty bundle. The weights
`w` are arbitrary reals. Source: Blumrosen and Nisan (2007), Definition 11.17. -/
def unitDemand (w : M → ℝ) (S : Finset M) : ℝ := S.fold max 0 w

/-- **Normalization.** The empty bundle is worth `0`. -/
@[simp] theorem unitDemand_empty (w : M → ℝ) : unitDemand w ∅ = 0 := fold_empty

/-- **Upper bounds on a unit-demand value.** -/
theorem unitDemand_le_iff {w : M → ℝ} {S : Finset M} {c : ℝ} :
    unitDemand w S ≤ c ↔ 0 ≤ c ∧ ∀ j ∈ S, w j ≤ c := fold_max_le c

/-- **Lower bounds on a unit-demand value.** -/
theorem le_unitDemand_iff {w : M → ℝ} {S : Finset M} {c : ℝ} :
    c ≤ unitDemand w S ↔ c ≤ 0 ∨ ∃ j ∈ S, c ≤ w j := le_fold_max c

/-- **The outside option.** A unit-demand value is never negative. -/
theorem unitDemand_nonneg (w : M → ℝ) (S : Finset M) : 0 ≤ unitDemand w S :=
  le_unitDemand_iff.2 (Or.inl le_rfl)

/-- **Each item is a lower bound.** -/
theorem le_unitDemand_of_mem (w : M → ℝ) {S : Finset M} {j : M} (hj : j ∈ S) :
    w j ≤ unitDemand w S :=
  le_unitDemand_iff.2 (Or.inr ⟨j, hj, le_rfl⟩)

/-- **Singleton bundles.** A single item is worth its weight, or `0` if the weight is
negative. -/
theorem unitDemand_singleton [DecidableEq M] (w : M → ℝ) (j : M) :
    unitDemand w {j} = max (w j) 0 := fold_singleton

/-- **Free disposal.** A unit-demand valuation is monotone. -/
theorem unitDemand_mono (w : M → ℝ) : Monotone (unitDemand w) := fun _ T hST =>
  unitDemand_le_iff.2 ⟨unitDemand_nonneg w T, fun _ hj => le_unitDemand_of_mem w (hST hj)⟩

/-- **One item suffices.** Every bundle contains at most one item whose weight, summed over
that subset, is the unit-demand value: a best item if some item has positive weight, nothing
otherwise. -/
theorem exists_subset_card_le_one_sum_eq (w : M → ℝ) (S : Finset M) :
    ∃ T ⊆ S, #T ≤ 1 ∧ ∑ j ∈ T, w j = unitDemand w S := by
  classical
  by_cases h : ∃ j ∈ S, 0 < w j
  · obtain ⟨j, hj, hpos⟩ := h
    obtain ⟨k, hk, hmax⟩ := S.exists_max_image w ⟨j, hj⟩
    refine ⟨{k}, singleton_subset_iff.2 hk, (card_singleton k).le, ?_⟩
    rw [sum_singleton]
    exact le_antisymm (le_unitDemand_of_mem w hk)
      (unitDemand_le_iff.2 ⟨(hpos.trans_le (hmax j hj)).le, hmax⟩)
  · simp only [not_exists, not_and, not_lt] at h
    refine ⟨∅, empty_subset S, by simp, ?_⟩
    rw [sum_empty]
    exact le_antisymm (unitDemand_nonneg w S) (unitDemand_le_iff.2 ⟨le_rfl, h⟩)

/-- **A bundle of at most one item is worth at least its weight.** Equality fails only for a
single item of negative weight, which the outside option replaces by `0`. -/
theorem sum_le_unitDemand_of_card_le_one (w : M → ℝ) {T : Finset M} (hT : #T ≤ 1) :
    ∑ j ∈ T, w j ≤ unitDemand w T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simp
  · have : T = {k} := eq_singleton_iff_unique_mem.2 ⟨hk, fun x hx => card_le_one.1 hT x hx k hk⟩
    subst this
    rw [sum_singleton]
    exact le_unitDemand_of_mem w hk

/-- **Equality for nonnegative weights.** -/
theorem sum_eq_unitDemand_of_card_le_one (w : M → ℝ) {T : Finset M} (hT : #T ≤ 1)
    (hw : ∀ j ∈ T, 0 ≤ w j) : ∑ j ∈ T, w j = unitDemand w T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simp
  · have : T = {k} := eq_singleton_iff_unique_mem.2 ⟨hk, fun x hx => card_le_one.1 hT x hx k hk⟩
    subst this
    rw [sum_singleton, unitDemand_singleton, max_eq_left (hw k hk)]

/-! ### Matchings -/

/-- **Bipartite matching.** An assignment `B` of item sets to bidders whose edges
`{(i, j) | j ∈ B i}` form a matching of the complete bipartite graph on bidders and items: no
item is matched twice (the sets are pairwise disjoint) and no bidder is matched twice (each set
has at most one element). Unmatched bidders and items are allowed. -/
def IsMatching (B : ι → Finset M) : Prop := Set.univ.PairwiseDisjoint B ∧ ∀ i, #(B i) ≤ 1

/-- **Matching weight.** The total weight `∑_{(i, j) matched} w i j`. -/
def matchingWeight [Fintype ι] (w : ι → M → ℝ) (B : ι → Finset M) : ℝ :=
  ∑ i, ∑ j ∈ B i, w i j

/-- **Unit-demand welfare.** The welfare of an allocation `A` when bidder `i` is unit demand
with weights `w i`. -/
def unitDemandWelfare [Fintype ι] (w : ι → M → ℝ) (A : ι → Finset M) : ℝ :=
  ∑ i, unitDemand (w i) (A i)

/-- **The empty allocation.** Giving every bidder nothing is feasible. -/
theorem pairwiseDisjoint_empty : Set.univ.PairwiseDisjoint (fun _ : ι => (∅ : Finset M)) :=
  fun _ _ _ _ _ => disjoint_empty_left _

/-- **The empty matching.** -/
theorem isMatching_empty : IsMatching (fun _ : ι => (∅ : Finset M)) :=
  ⟨pairwiseDisjoint_empty, fun _ => by simp⟩

/-- **From allocations to matchings.** Every feasible allocation of disjoint bundles can be
thinned to a matching, keeping at most one item of each bidder's bundle, whose weight equals the
unit-demand welfare of the allocation. Empty bundles, zero weights and negative weights are
allowed. Source: Blumrosen and Nisan (2007), §11.7.1. -/
theorem exists_isMatching_subset_eq [Fintype ι] (w : ι → M → ℝ) {A : ι → Finset M}
    (hA : Set.univ.PairwiseDisjoint A) :
    ∃ B : ι → Finset M, IsMatching B ∧ (∀ i, B i ⊆ A i) ∧
      matchingWeight w B = unitDemandWelfare w A := by
  choose B hBA hcard hsum using fun i => exists_subset_card_le_one_sum_eq (w i) (A i)
  exact ⟨B, ⟨hA.mono fun i => hBA i, hcard⟩, hBA, Finset.sum_congr rfl fun i _ => hsum i⟩

/-- **From matchings to allocations.** A matching is a feasible allocation whose unit-demand
welfare is at least its weight. -/
theorem matchingWeight_le_unitDemandWelfare [Fintype ι] (w : ι → M → ℝ) {B : ι → Finset M}
    (hB : IsMatching B) : matchingWeight w B ≤ unitDemandWelfare w B :=
  Finset.sum_le_sum fun i _ => sum_le_unitDemand_of_card_le_one (w i) (hB.2 i)

/-- **Equality for nonnegative matched weights.** -/
theorem matchingWeight_eq_unitDemandWelfare [Fintype ι] (w : ι → M → ℝ) {B : ι → Finset M}
    (hB : IsMatching B) (hw : ∀ i, ∀ j ∈ B i, 0 ≤ w i j) :
    matchingWeight w B = unitDemandWelfare w B :=
  Finset.sum_congr rfl fun i _ => sum_eq_unitDemand_of_card_le_one (w i) (hB.2 i) (hw i)

/-- **Attainable unit-demand welfare values.** -/
def unitDemandWelfareValues [Fintype ι] (w : ι → M → ℝ) : Set ℝ :=
  {x | ∃ A : ι → Finset M, Set.univ.PairwiseDisjoint A ∧ unitDemandWelfare w A = x}

/-- **Attainable matching weights.** -/
def matchingWeightValues [Fintype ι] (w : ι → M → ℝ) : Set ℝ :=
  {x | ∃ B : ι → Finset M, IsMatching B ∧ matchingWeight w B = x}

/-- **The two optimization problems have the same optimum.** A real number is the maximum
unit-demand welfare over feasible allocations if and only if it is the maximum weight of a
matching. -/
theorem isGreatest_unitDemandWelfare_iff [Fintype ι] (w : ι → M → ℝ) (x : ℝ) :
    IsGreatest (unitDemandWelfareValues w) x ↔ IsGreatest (matchingWeightValues w) x := by
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hub⟩
    obtain ⟨B, hB, -, hBw⟩ := exists_isMatching_subset_eq w hA
    refine ⟨⟨B, hB, hBw⟩, ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    exact (matchingWeight_le_unitDemandWelfare w hC).trans (hub ⟨C, hC.1, rfl⟩)
  · rintro ⟨⟨B, hB, rfl⟩, hub⟩
    refine ⟨⟨B, hB.1, ?_⟩, ?_⟩
    · apply le_antisymm _ (matchingWeight_le_unitDemandWelfare w hB)
      obtain ⟨C, hC, -, hCw⟩ := exists_isMatching_subset_eq w hB.1
      exact hCw ▸ hub ⟨C, hC, rfl⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨C, hC, -, hCw⟩ := exists_isMatching_subset_eq w hA
      exact hCw ▸ hub ⟨C, hC, rfl⟩

/-- **Finite optimum.** With finitely many bidders and items, some feasible allocation maximizes
unit-demand welfare (the empty allocation shows the feasible set is nonempty). -/
theorem exists_isGreatest_unitDemandWelfare [Fintype ι] [Fintype M] (w : ι → M → ℝ) :
    ∃ x, IsGreatest (unitDemandWelfareValues w) x := by
  classical
  obtain ⟨A, hA, hmax⟩ := Set.exists_max_image {A : ι → Finset M | Set.univ.PairwiseDisjoint A}
    (unitDemandWelfare w) ((Set.toFinite Set.univ).subset (Set.subset_univ _))
    ⟨_, pairwiseDisjoint_empty⟩
  exact ⟨_, ⟨A, hA, rfl⟩, by rintro _ ⟨C, hC, rfl⟩; exact hmax C hC⟩

/-- **A maximum-weight matching exists**, and its weight is the maximum unit-demand welfare. -/
theorem exists_isGreatest_matchingWeight [Fintype ι] [Fintype M] (w : ι → M → ℝ) :
    ∃ x, IsGreatest (unitDemandWelfareValues w) x ∧ IsGreatest (matchingWeightValues w) x := by
  obtain ⟨x, hx⟩ := exists_isGreatest_unitDemandWelfare w
  exact ⟨x, hx, (isGreatest_unitDemandWelfare_iff w x).1 hx⟩

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
