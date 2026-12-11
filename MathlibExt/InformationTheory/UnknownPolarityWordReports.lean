/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Binary decoding with unknown global polarity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan discusses symmetric Hamming
substitutions. The extra polarity choice is shared by all coordinates within one transmission; it
is not an independent per-symbol flip.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UnknownPolarityWordReports
open Finset
variable {I : Type*} [Fintype I]

/-- **Disagreement count for two binary words.** Work with raw counts on a finite
coordinate set, so the empty word is allowed and no normalization by length is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan defines Hamming distance for
aligned words. Here discrepancy is an integer count before a possible global polarity change. -/
def dist (x y : I → Bool) := #{i : I | x i ≠ y i}

/-- **Report after an unknown common flip.** Starting from the word or its complement,
change at most the indicated number of coordinates. Each word's polarity may be chosen
separately; the received report itself has one fixed orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book tests agreement of Hamming
neighborhoods. Allowing a single unknown polarity per word is a separate channel assumption. -/
def reports (x : I → Bool) (r : ℕ) (z : I → Bool) := dist x z ≤ r ∨ dist (fun i ↦ !(x i)) z ≤ r

private theorem raw (x y : I → Bool) (r s : ℕ) :
    (∃ z,dist x z ≤ r ∧ dist y z ≤ s) ↔ dist x y ≤ r+s := by
  classical
  let D := univ.filter (fun i ↦ x i ≠ y i)
  constructor
  · rintro ⟨z,h,k⟩
    have sub : D ⊆ (univ.filter (fun i ↦ x i ≠ z i)) ∪ (univ.filter (fun i ↦ y i ≠ z i)) := by
      intro i hi; simp only [D,mem_filter,mem_univ,true_and] at hi
      simp only [mem_union,mem_filter,mem_univ,true_and]; by_cases h : x i=z i <;> grind
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add h k))
  · intro h; obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (min_le_right r D.card)
    let z := fun i ↦ if i ∈ T then y i else x i
    have left : univ.filter (fun i ↦ x i ≠ z i)=T := by
      ext i; by_cases m : i ∈ T
      · have d := (mem_filter.mp (sub m)).2; simp [z,m,d]
      · simp [z,m]
    have right : univ.filter (fun i ↦ y i ≠ z i)=D \ T := by
      ext i; by_cases m : i ∈ T <;> simp [D,z,m,ne_comm]
    change D.card ≤ r+s at h
    exact ⟨z,by simpa only [dist,left,sz] using min_le_left r D.card,
      by simp only [dist,right,card_sdiff_of_subset sub,sz]; omega⟩

/-- **Compatibility criterion for two polarity-ambiguous words.** For finite binary
words and separate nonnegative substitution budgets, a common report exists exactly when
the sum of the budgets reaches the smaller of the number of disagreements and the number
of agreements. This includes equal and complementary words at zero radius and does not
need an even block length. Failure of the inequality is precisely pairwise distinguishability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan relates minimum Hamming
distance to decoding. Here the centers range over two antipodal representatives and the midpoint
can split the errors unequally. -/
theorem confusable (x y : I → Bool) (r s : ℕ) :
    (∃ z,reports x r z ∧ reports y s z) ↔ min (dist x y) (Fintype.card I-dist x y) ≤ r+s := by
  classical
  let neg := fun (w : I → Bool) i ↦ !(w i)
  have nx (a b : I → Bool) : dist (neg a) b=Fintype.card I-dist a b := by
    have e : univ.filter (fun i ↦ neg a i ≠ b i)=univ.filter (fun i ↦ ¬ a i ≠ b i) := by
      ext i; simp only [mem_filter,mem_univ,true_and]; dsimp only [neg]
      cases a i <;> cases b i <;> decide
    have k := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i ↦ a i ≠ b i)
    simp only [card_univ] at k; dsimp only [dist]; rw [e]; omega
  have symm (a b : I → Bool) : dist a b=dist b a := by simp [dist,ne_comm]
  have ny : dist x (neg y)=Fintype.card I-dist x y := by rw [symm,nx,symm y x]
  have nn : dist (neg x) (neg y)=dist x y := by
    unfold dist; congr 1; ext i; simp only [neg,mem_filter,mem_univ,true_and]
    cases x i <;> cases y i <;> decide
  rw [min_le_iff]; constructor
  · rintro ⟨z,h,k⟩; rcases h with h|h <;> rcases k with k|k
    · exact Or.inl ((raw x y r s).mp ⟨z,h,k⟩)
    · exact Or.inr (ny ▸ (raw x (neg y) r s).mp ⟨z,h,k⟩)
    · exact Or.inr (nx x y ▸ (raw (neg x) y r s).mp ⟨z,h,k⟩)
    · exact Or.inl (nn ▸ (raw (neg x) (neg y) r s).mp ⟨z,h,k⟩)
  · rintro (h|h)
    · obtain ⟨z,l,t⟩ := (raw x y r s).mpr h; exact ⟨z,Or.inl l,Or.inl t⟩
    · obtain ⟨z,l,t⟩ := (raw (neg x) y r s).mpr ((nx x y).symm ▸ h); exact ⟨z,Or.inr l,Or.inl t⟩

end MathlibExt.InformationTheory.UnknownPolarityWordReports
