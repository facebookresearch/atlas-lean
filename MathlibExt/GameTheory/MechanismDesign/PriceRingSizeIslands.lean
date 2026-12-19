/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Prescribing profitable buyout sizes among ranked losing bids -/

@[expose] public section
namespace MathlibExt.GameTheory.PriceRingSizeIslands
open Finset

/-- **Index of the surviving price-setting bid.** Rivals have indices $0$ through
$n-1$ in decreasing price order. The reserve at index $n$ cannot be bought out. A
withdrawal roster $S$ removes the offers at its indices, so the next price is the
first remaining offer, including the reserve when all rivals withdraw.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares action
payoffs. The withdrawal experiment with a fixed compensation rate is defined here. -/
def survivor (n : ℕ) (S : Finset ℕ) := (insert n (range n \ S)).min' ⟨n, mem_insert_self ..⟩

/-- **One bid ladder can select any prescribed set of profitable coalition sizes.**
Fix any nonnegative number $n$ of losing bidders and choose independently for each
positive size up to $n$ whether withdrawals should pay. There are strictly decreasing
positive integer offers including a reserve, below a fixed winning bid, for which the
winner's price savings strictly exceed three units per withdrawing rival exactly on
the desired prefix rosters. All other rosters have no positive net gain, even when
they contain most of the above-reserve bids. The empty roster gains zero. Only the
winner and the compensated losing bidders are involved; the winning rank never changes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparing
feasible actions. The inverse construction for profitable withdrawal rosters is proved here. -/
theorem islands (n : ℕ) (want : ℕ → Bool) :
    ∃ p : ℕ → ℤ, (∀ i≤n, 0<p i) ∧ (∀ i j, i<j → j≤n → p j<p i) ∧
      ∀ S : Finset ℕ, S ⊆ range n → let gain := p 0 - p (survivor n S) - 3 * S.card
        (0<gain ↔ 0<S.card ∧ want S.card=true ∧ S=range S.card) ∧
          (S.Nonempty → gain≠0) ∧ (S=∅ → gain=0) := by
  let bump := fun i : ℕ => if i=0 then (0:ℤ) else if want i then -1 else 1
  let p := fun i : ℕ => 3 * ((n:ℤ) + 1 - i) + bump i
  have bd i : -1≤bump i ∧ bump i≤1 := by dsimp [bump]; split_ifs <;> omega
  have init : bump 0=0 := by simp [bump]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i hi; dsimp [p]; have z := bd i; omega
  · intro i j ij _; dsimp [p]; have a := bd i; have b := bd j; omega
  · intro S sub gain; let r := survivor n S
    let A := insert n (range n \ S); have mem : r ∈ A := Finset.min'_mem _ _
    have low i (hi : i ∈ A) : r ≤ i := Finset.min'_le _ _ hi
    have rn : r≤n := low _ (mem_insert_self ..)
    have initial : range r ⊆ S := by
      intro i hi; have ir := mem_range.mp hi; by_contra no
      have en : i ∈ A := mem_insert_of_mem (mem_sdiff.mpr ⟨mem_range.mpr (by omega), no⟩)
      have z := low i en; omega
    have rc := card_le_card initial; rw [card_range] at rc
    have eq : r=S.card ↔ S=range S.card := by
      constructor
      · intro z; rw [z] at initial; exact (eq_of_subset_of_card_le initial (by simp)).symm
      · intro z; by_contra no; have lt : r<S.card := by omega
        have ins : r ∈ S := by
          exact (congrArg (fun U : Finset ℕ => r ∈ U) z).mpr (mem_range.mpr lt)
        have sn := card_le_card sub; rw [card_range] at sn
        rcases mem_insert.mp mem with e|m
        · omega
        · exact (mem_sdiff.mp m).2 ins
    have id : gain=3 * (r:ℤ) - 3 * (S.card:ℤ) - bump r := by dsimp [gain, p, r]; rw [init]; ring
    have sign : 0<gain ↔ 0<S.card ∧ want S.card=true ∧ S=range S.card := by
      by_cases same : r=S.card
      · rw [id, same]; have pref := eq.mp same; by_cases emp : S.card=0
        · simp [emp, bump]
        · have val : bump S.card=if want S.card then -1 else 1 := by simp [bump, emp]
          rw [val]; cases h : want S.card
          · exact iff_of_false (by norm_num) (fun hh => Bool.noConfusion hh.2.1)
          · simp only [↓reduceIte, true_and, sub_self, zero_sub, neg_neg]
            exact iff_of_true (by decide) ⟨Nat.pos_of_ne_zero emp, pref⟩
      · have lt : r<S.card := by omega
        have cap := bd r; have noPref := mt eq.mpr same
        simp only [noPref, and_false, iff_false, not_lt]; omega
    refine ⟨sign, ?_, ?_⟩
    · intro ne; have pos := card_pos.mpr ne; intro zero
      by_cases same : r=S.card
      · rw [id, same] at zero; dsimp [bump] at zero; split_ifs at zero <;> omega
      · have cap := bd r; omega
    · rintro rfl; have r0 : r=0 := by simpa using rc
      rw [id, r0, init]; simp

end MathlibExt.GameTheory.PriceRingSizeIslands
