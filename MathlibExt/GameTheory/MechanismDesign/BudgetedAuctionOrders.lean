/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Order effects for irrevocable budgeted purchases -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BudgetedAuctionOrders

open Finset

/-- **Irrevocable purchases.** An auction sequence offers distinct desirable items at
known nonnegative threshold prices. On each arrival a bidder buys the item when its price
is no more than the unspent budget, including equality; otherwise it passes. Skipped items
are not revisited. The initial budget is nonnegative. This models a fixed acceptance policy,
not a claim that buying every affordable item is optimal for the bidder's utility.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the price
in a second-price auction. The budgeted sequence of threshold offers is defined here. -/
def picks {I : Type*} [DecidableEq I] (c : I → ℝ) : List I → ℝ → Finset I
  | [], _ => ∅
  | i::xs, B => if c i ≤ B then insert i (picks c xs (B - c i)) else picks c xs B

private theorem sub {I : Type*} [DecidableEq I] (c : I → ℝ) (xs : List I) (B : ℝ) :
    picks c xs B ⊆ xs.toFinset := by
  induction xs generalizing B with
  | nil => simp [picks]
  | cons i xs ih => simp only [picks, List.toFinset_cons]; split_ifs
                    · exact insert_subset_insert _ (ih _)
                    · exact (ih _).trans (subset_insert ..)

private theorem cert {I : Type*} [DecidableEq I] (c : I → ℝ) (nn : ∀ i, 0 ≤ c i) (xs : List I)
    (nd : xs.Nodup) (B : ℝ) (bn : 0 ≤ B) : let S := picks c xs B
    (∑ i ∈ S, c i) ≤ B ∧ ∀ i ∈ xs.toFinset, i ∉ S → B - (∑ j ∈ S, c j) < c i := by
  induction xs generalizing B with
  | nil => simpa [picks] using bn
  | cons i xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    dsimp only [picks]; rw [List.toFinset_cons]; split_ifs with buy
    · have out : i ∉ picks c xs (B - c i) := fun hi => fresh (List.mem_toFinset.mp (sub c xs _ hi))
      obtain ⟨pay, skip⟩ := ih tail (B - c i) (sub_nonneg.mpr buy)
      rw [sum_insert out]; refine ⟨by linarith, ?_⟩; intro j mem miss
      have ne := ne_of_mem_of_not_mem (mem_insert_self i _) miss
      obtain h|h := mem_insert.mp mem
      · exact (ne h.symm).elim
      · have w := skip j h (fun hj => miss (mem_insert_of_mem hj)); linarith
    · obtain ⟨pay, skip⟩ := ih tail B bn; refine ⟨pay, ?_⟩; intro j mem miss
      obtain rfl|h := mem_insert.mp mem
      · linarith [sum_nonneg (s := picks c xs B) fun k _ => nn k]
      · exact skip j h miss

private theorem buyPrefix {I : Type*} [DecidableEq I] (c : I → ℝ) (nn : ∀ i, 0 ≤ c i)
    (l r : List I) (nd : l.Nodup) (B : ℝ) (fit : (∑ i ∈ l.toFinset, c i) ≤ B) :
    picks c (l++r) B=l.toFinset ∪ picks c r (B-∑ i ∈ l.toFinset, c i) := by
  induction l generalizing B with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have out : i ∉ l.toFinset := by simpa using fresh
    simp only [List.toFinset_cons, sum_insert out] at fit ⊢
    have buy : c i ≤ B := by linarith [sum_nonneg (s := l.toFinset) fun i _ => nn i]
    rw [List.cons_append, picks, ite_eq_left buy, ih nd (B - c i) (by linarith)]
    rw [show B - c i - (∑ j ∈ l.toFinset, c j)=B - (c i+∑ j ∈ l.toFinset, c j) by ring,
      insert_union]

/-- **All achievable purchase sets.** Fix the finite offered set $U$. With nonnegative
prices and budget $B≥0$, a subset $S$ can be the final purchase set for some order of all
items exactly when its total price is at most $B$ and every excluded item costs strictly
more than the remaining cash. Equivalently the achievable sets are precisely the feasible
sets maximal under inclusion. For each one, every listing of $S$ followed by its complement
realizes it; no optimization over bids or values is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the single-item
payment. The order characterization of the budget policy is proved here. -/
theorem outcomes {I : Type*} [DecidableEq I] (U S : Finset I) (c : I → ℝ) (B : ℝ)
    (nn : ∀ i, 0 ≤ c i) (bn : 0 ≤ B) :
    (∃ l : List I, l.Nodup ∧ l.toFinset=U ∧ picks c l B=S) ↔
      S ⊆ U ∧ (∑ i ∈ S, c i) ≤ B ∧ ∀ i ∈ U\S, B - (∑ j ∈ S, c j) < c i := by
  classical
  constructor
  · rintro ⟨l, nd, rfl, rfl⟩; obtain ⟨p, q⟩ := cert c nn l nd B bn
    exact ⟨sub c l B, p, fun i hi => q _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2⟩
  · rintro ⟨su, p, skip⟩; let r := (U\S).toList
    have empty (l : List I) (mem : ∀ i ∈ l, i ∈ U\S) : picks c l (B-∑ j ∈ S, c j)=∅ := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [picks, ite_eq_right (not_le.mpr (skip _ (mem a (by simp))))]
                       exact ih fun i h => mem i (by simp [h])
    refine ⟨S.toList++r, ?_, ?_, ?_⟩
    · apply List.nodup_append.mpr; refine ⟨nodup_toList _, nodup_toList _, ?_⟩
      rintro a aS _ aR rfl; exact (mem_sdiff.mp (mem_toList.mp aR)).2 (mem_toList.mp aS)
    · simp [r, union_sdiff_of_subset su]
    · rw [buyPrefix c nn _ _ (nodup_toList _) B (by simpa using p), toList_toFinset]
      rw [empty _ (fun i h => mem_toList.mp h), union_empty]

/-- **When order has no effect.** For finitely many desirable items, nonnegative prices
and an initial budget $B≥0$, every full ordering produces the same purchase set if and
only if the sum of prices of all individually affordable items is at most $B$. If so,
that common set contains exactly those individually affordable items. If not, at least
two orders differ, even if their final total spending happens to be the same.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, provides the threshold
price. The order-invariance test is proved here. -/
theorem invariant {I : Type*} [DecidableEq I] (U : Finset I) (c : I → ℝ) (B : ℝ)
    (nn : ∀ i, 0 ≤ c i) (bn : 0 ≤ B) : let A := U.filter fun i => c i ≤ B
    (∃ S, ∀ l : List I, l.Nodup → l.toFinset=U → picks c l B=S) ↔ (∑ i ∈ A, c i) ≤ B := by
  classical
  intro A; constructor
  · rintro ⟨S, h⟩; have common := h U.toList U.nodup_toList U.toList_toFinset
    have ss : A ⊆ S := by
      intro i hi; obtain ⟨iu, ok⟩ := mem_filter.mp hi
      let r := (U.erase i).toList
      have win := h (i::r) (by simp [r, nodup_toList]) (by simp [r, iu])
      rw [← win, picks, ite_eq_left ok]; exact mem_insert_self ..
    have pay := (cert c nn _ U.nodup_toList B bn).1; rw [common] at pay
    exact (sum_le_sum_of_subset_of_nonneg ss (fun i _ _ => nn i)).trans pay
  · intro pay; refine ⟨A, ?_⟩; intro l nd eq; let S := picks c l B
    obtain ⟨su, cost, strict⟩ := (outcomes U S c B nn bn).1 ⟨l, nd, eq, rfl⟩
    have sa : S ⊆ A :=
      fun i hi => mem_filter.mpr ⟨su hi, (single_le_sum (fun j _ => nn j) hi).trans cost⟩
    apply Subset.antisymm sa; intro i hi; by_contra out
    have one : insert i S ⊆ A := insert_subset hi sa
    have more := sum_le_sum_of_subset_of_nonneg (f := c) one (fun j _ _ => nn j)
    rw [sum_insert out] at more; linarith [strict i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1, out⟩)]

end MathlibExt.GameTheory.BudgetedAuctionOrders
