/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Row and column error budgets for competing arrays

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate disagreements and decoding, pp. 132–134. Vadhan considers worst-case symbol
errors. The different line budgets and nested-neighborhood optimum for matrix-shaped words are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CrossedLineCorruptionBudgets
open Finset
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]

/-- **Disagreement neighborhood of a row.** These are the columns where the two
candidate array words carry different symbols in the specified row. Repeated symbols
within either candidate cause no exception.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate disagreements and decoding, pp. 132–134. Vadhan defines coordinatewise
disagreement of words. Here the coordinates are a product of two finite index sets. -/
def neighborhood (x y : I → J → A) (i : I) := univ.filter (fun j ↦ x i j≠y i j)

/-- **Crossed line budgets and the nested-neighborhood optimum.** In one
transmission arbitrary entries may be changed in at most $a$ rows, and in the other
in at most $b$ columns. A common word exists if and only if some allowed column set
contains every disagreement of all but at most $a$ rows. When the row neighborhoods
are nested by inclusion the least row budget is the number having more than $b$
disagreements. This holds even when one of the index sets is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate disagreements and decoding, pp. 132–134. Vadhan models bounded word corruption.
The crossed row/column channel and exact nested-case frontier are proved here. -/
theorem frontier [DecidableEq J] (x y : I → J → A) (b : ℕ) :
    let N := neighborhood x y
    let common := fun a ↦ ∃ (z : I → J → A) (S : Finset I) (T : Finset J),
      S.card≤a ∧ T.card≤b ∧ (∀ i ∉ S,∀ j,z i j=x i j) ∧ (∀ j ∉ T,∀ i,z i j=y i j)
    let wide := univ.filter (fun i ↦ b<(N i).card)
    (∀ a,common a ↔ ∃ T : Finset J,T.card≤b ∧ (univ.filter (fun i ↦ ¬N i ⊆ T)).card≤a) ∧
      (∀ a,common a → wide.card≤a) ∧
      ((∀ i j,N i ⊆ N j ∨ N j ⊆ N i) → ∀ a,common a ↔ wide.card≤a) := by
  classical
  intro N common wide
  have crit a : common a ↔ ∃ T : Finset J,T.card≤b ∧ (univ.filter (fun i ↦ ¬N i ⊆ T)).card≤a := by
    constructor
    · rintro ⟨z,S,T,sa,tb,hx,hy⟩; refine ⟨T,tb,(card_le_card ?_).trans sa⟩
      intro i hi; by_contra out; apply (mem_filter.mp hi).2; intro j hj; by_contra miss
      exact (mem_filter.mp hj).2 ((hx i out j).symm.trans (hy j miss i))
    · rintro ⟨T,sz,lim⟩; let S := univ.filter (fun i ↦ ¬N i ⊆ T)
      let z := fun i j ↦ if i ∈ S then y i j else x i j
      refine ⟨z,S,T,lim,sz,fun i hi j ↦ by simp [z,hi],?_⟩; intro j outside i
      by_cases h : i ∈ S; · simp [z,h]
      have sub : N i ⊆ T := by simpa [S] using h
      have eq : x i j=y i j := by by_contra ne; exact outside (sub (mem_filter.mpr ⟨mem_univ _,ne⟩))
      simp [z,h,eq]
  have lower a (h : common a) : wide.card≤a := by
    obtain ⟨T,sz,lim⟩ := (crit a).mp h; apply le_trans (card_le_card ?_) lim
    intro i hi; exact mem_filter.mpr ⟨mem_univ _,fun sub ↦
      (not_le.mpr (mem_filter.mp hi).2) ((card_le_card sub).trans sz)⟩
  refine ⟨crit,lower,?_⟩; intro chain a; constructor; · exact lower a
  intro ok; apply (crit a).mpr; let short := univ.filter (fun i ↦ (N i).card≤b)
  by_cases existsShort : short.Nonempty
  · obtain ⟨r,hr,largest⟩ := exists_max_image short (fun i ↦ (N i).card) existsShort
    refine ⟨N r,(mem_filter.mp hr).2,le_trans (card_le_card ?_) ok⟩; intro i hi
    by_contra bad; have small : (N i).card≤b := by simpa [wide] using bad
    have nr := (mem_filter.mp hi).2; rcases chain i r with l|l; · exact nr l
    exact nr (eq_of_subset_of_card_le l
      (largest i (mem_filter.mpr ⟨mem_univ _,small⟩)) ▸ Subset.rfl)
  · refine ⟨∅,by simp,le_trans (card_le_card ?_) ok⟩; intro i _; apply mem_filter.mpr
    exact ⟨mem_univ _,lt_of_not_ge fun h ↦ existsShort ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩

end MathlibExt.InformationTheory.CrossedLineCorruptionBudgets
