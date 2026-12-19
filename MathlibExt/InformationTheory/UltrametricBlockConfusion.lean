/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Ambiguity in products of ultrametric blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses the ordinary symbol
Hamming metric. The partition test for sums of ultrametrics and indivisible block costs is derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.UltrametricBlockConfusion
open Finset
variable {I A : Type*} [Fintype I]

/-- **Cost on a collection of blocks.** Add the coordinate-specific dissimilarities
between the two words over just the chosen blocks. These measurements are integer-valued;
there is no normalization by the length of the word or the size of the block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan counts symbol disagreements.
This definition instead adds distances of entire blocks. -/
def cost (d : I → A → A → ℕ) (x y : I → A) (T : Finset I) := ∑ i ∈ T,d i (x i) (y i)

/-- **Block partition criterion.** For finitely many blocks, suppose each block cost is
symmetric, zero on the diagonal and satisfies the ultrametric triangle inequality. Two
parents have a common observation within separate closed integer budgets exactly when the
blocks can be partitioned so that each parent pays the full parental distance on its share.
Any feasible observation can therefore be replaced by one that uses only parental blocks.
A bound on the sum of both budgets alone need not suffice: large block costs are indivisible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 concerns ordinary
substitution balls. This indivisible-block test for a sum of ultrametrics is derived here. -/
theorem splitCosts [DecidableEq I] (d : I → A → A → ℕ) (zero : ∀ i a, d i a a = 0)
    (sym : ∀ i a b, d i a b = d i b a) (ultra : ∀ i a b c, d i a b ≤ max (d i a c) (d i b c))
    (x y : I → A) (s t : ℕ) :
    (∃ z : I → A, cost d x z univ ≤ s ∧ cost d y z univ ≤ t) ↔
      ∃ T : Finset I, cost d x y T ≤ s ∧ cost d x y Tᶜ ≤ t := by
  classical
  constructor
  · rintro ⟨z,hx,hy⟩
    let T := univ.filter (fun i ↦ d i (x i) (y i) ≤ d i (x i) (z i))
    refine ⟨T,le_trans ?_ hx,le_trans ?_ hy⟩
    · exact (sum_le_sum (fun i hi ↦ (mem_filter.mp hi).2)).trans
        (sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))
    · apply (sum_le_sum (s := Tᶜ) (g := fun i ↦ d i (y i) (z i)) _).trans
        (sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))
      intro i hi; have not := mem_compl.mp hi; simp [T] at not
      have h := ultra i (x i) (y i) (z i); omega
  · rintro ⟨T,hx,hy⟩
    let z := fun i ↦ if i ∈ T then y i else x i
    have left : cost d x z univ = cost d x y T := by
      unfold cost; rw [← sum_add_sum_compl T]; have e : (∑ i ∈ Tᶜ, d i (x i) (z i)) = 0 := by
        apply sum_eq_zero; intro i hi; simp [z,mem_compl.mp hi,zero]
      rw [e,add_zero]; apply sum_congr rfl; intro i hi; simp [z,hi]
    have right : cost d y z univ = cost d x y Tᶜ := by
      unfold cost; rw [← sum_add_sum_compl T]; have e : (∑ i ∈ T, d i (y i) (z i)) = 0 := by
        apply sum_eq_zero; intro i hi; simp [z,hi,zero]
      rw [e,zero_add]; apply sum_congr rfl; intro i hi
      simpa [z,mem_compl.mp hi] using sym i (y i) (x i)
    exact ⟨z,left ▸ hx,right ▸ hy⟩

end MathlibExt.InformationTheory.UltrametricBlockConfusion
