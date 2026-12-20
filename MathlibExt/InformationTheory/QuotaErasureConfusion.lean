/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Decoding with blockwise erasure quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan treats ordinary symbol
substitutions and relative distances. This joint erasure-and-substitution criterion with separate
block caps is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuotaErasureConfusion
open Finset
variable {I A B : Type*} [Fintype I] [DecidableEq A] [DecidableEq B] [Fintype B]

/-- **Disagreements in a block.** The finite set of coordinates in the given block at which
the two words differ. Blocks may be empty; each position has exactly one block label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan counts normalized mismatches
of two words. This localized finite set uses unnormalized counts. -/
def diffs (block : I → B) (x y : I → A) (b : B) := univ.filter (fun i ↦ block i=b ∧ x i ≠ y i)

/-- **Block quotas and substitutions.** A common erased set respects one cap per block.
On the visible coordinates a common observation must fit the respective substitution budgets.
A filler on erased positions has no meaning. For arbitrary finite coordinates and blocks,
a common observation exists iff the sum of the positive blockwise residual disagreements
after erasing up to quota is at most the sum of the two substitution budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 concerns ordinary
open substitution balls. The blockwise erasure model, closed budgets and exact feasibility test
are derived here. -/
theorem feasible [DecidableEq I] (block : I → B) (x y : I → A) (q : B → ℕ) (a c : ℕ) :
    (∃ E : Finset I, ∃ z : I → A, (∀ b, (E.filter fun i ↦ block i=b).card ≤ q b) ∧
      #{i | i ∉ E ∧ x i ≠ z i} ≤ a ∧ #{i | i ∉ E ∧ y i ≠ z i} ≤ c) ↔
      (∑ b, ((diffs block x y b).card - q b)) ≤ a+c := by
  classical
  let D := univ.filter (fun i ↦ x i ≠ y i)
  have split (E : Finset I) : (D \ E).card = ∑ b, ((diffs block x y b) \ E).card := by
    have part : ∀ b, (D \ E).filter (fun i ↦ block i=b) = diffs block x y b \ E := by
      intro b; ext i; simp [D,diffs]; tauto
    simp_rw [← part]; exact (card_eq_sum_card_fiberwise (fun i _ ↦ mem_univ (block i)))
  constructor
  · rintro ⟨E,z,cap,ax,cy⟩
    have each b : (diffs block x y b).card-q b ≤ (diffs block x y b \ E).card := by
      let T := diffs block x y b; have incl : T ∩ E ⊆ E.filter (fun i ↦ block i=b) := by
        intro i h; obtain ⟨t,e⟩ := mem_inter.mp h; exact mem_filter.mpr ⟨e,(mem_filter.mp t).2.1⟩
      have := (card_le_card incl).trans (cap b); have eq := card_sdiff_add_card_inter T E
      change T.card - q b ≤ (T \ E).card; omega
    have incl : D \ E ⊆ univ.filter (fun i ↦ i ∉ E ∧ x i ≠ z i) ∪
          univ.filter (fun i ↦ i ∉ E ∧ y i ≠ z i) := by intro i; simp [D]; grind
    exact ((sum_le_sum fun b _ ↦ each b).trans_eq (split E).symm).trans
      ((card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add ax cy)))
  · intro h
    have pick b := (diffs block x y b).exists_subset_card_eq
      (min_le_left (diffs block x y b).card (q b))
    choose T sub size using pick
    let E := univ.biUnion T
    have inter b : diffs block x y b ∩ E = T b := by
      ext i; constructor
      · intro m; obtain ⟨u,t⟩ := mem_inter.mp m; obtain ⟨k,_,ki⟩ := mem_biUnion.mp t
        have eq : k=b := (mem_filter.mp (sub k ki)).2.1.symm.trans (mem_filter.mp u).2.1
        exact eq ▸ ki
      · intro m; exact mem_inter.mpr ⟨sub b m,mem_biUnion.mpr ⟨b,mem_univ _,m⟩⟩
    have cap b : E.filter (fun i ↦ block i=b) = T b := by
      ext i; constructor
      · intro m; obtain ⟨t,p⟩ := mem_filter.mp m; obtain ⟨k,_,ki⟩ := mem_biUnion.mp t
        have eq : k=b := (mem_filter.mp (sub k ki)).2.1.symm.trans p; exact eq ▸ ki
      · intro m; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,mem_univ _,m⟩,
          (mem_filter.mp (sub b m)).2.1⟩
    have count b : (diffs block x y b \ E).card = (diffs block x y b).card-q b := by
      have eq := card_sdiff_add_card_inter (diffs block x y b) E; rw [inter,size] at eq; omega
    have residual : (D \ E).card ≤ a+c := by rw [split]; simpa only [count] using h
    obtain ⟨S,ss,sz⟩ := (D \ E).exists_subset_card_eq (min_le_left (D \ E).card a)
    let z := fun i ↦ if i ∈ S then y i else x i
    have X : univ.filter (fun i ↦ i ∉ E ∧ x i ≠ z i) = S := by
      ext i; by_cases m : i ∈ S
      · have t := mem_sdiff.mp (ss m); simp [z,m,t.2,(mem_filter.mp t.1).2]
      · simp [z,m]
    have Y : univ.filter (fun i ↦ i ∉ E ∧ y i ≠ z i) = (D \ E) \ S := by
      ext i; by_cases m : i ∈ S <;> simp [D,z,m,ne_comm]; tauto
    exact ⟨E,z,fun b ↦ by rw [cap,size]; exact min_le_right ..,by rw [X,sz]; omega,
      by rw [Y,card_sdiff_of_subset ss,sz]; omega⟩

end MathlibExt.InformationTheory.QuotaErasureConfusion
