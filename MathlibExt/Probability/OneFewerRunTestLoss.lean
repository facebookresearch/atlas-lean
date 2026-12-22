/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Sharp cost of one fewer interval in an ordered event test

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, variation as an event test, p. 169. Vadhan takes a supremum over unrestricted events. The
one-fewer-run price for alternating signed masses is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneFewerRunTestLoss
open Finset

/-- **Number of accepted runs on an alternating chain.** There are $n+1$ positive
sites and $n$ intervening negative sites. Count the accepted sites and subtract the number
of adjacent accepted pairs. Each nonempty connected segment then contributes exactly one.
This integer expression also gives zero for the empty event.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, variation as an event test, p. 169. Vadhan takes event advantages on a finite alphabet.
The interval budget here uses the path order of that alphabet. -/
def runs {n : ℕ} (P : Finset (Fin (n + 1))) (N : Finset (Fin n)) : ℤ :=
  (P.card:ℤ)+N.card-∑ i ∈ N,((if i.castSucc∈P then (1:ℤ) else 0)+(if i.succ∈P then 1 else 0))

/-- **Giving up one accepted run costs the smallest signed-atom magnitude.**
Positive and negative atoms alternate on a finite line that starts and ends positive. Use
nonnegative magnitudes, and take the full positive set as the score baseline. With at most
$n$ accepted runs instead of $n+1$, missing one minimum positive site or including one
minimum intervening negative site attains the least loss. No selection with that budget
can do better. In particular the first loss can come from joining runs rather than deleting one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, variation as an event test, p. 169. Vadhan maximizes event mass differences. This sharp
restricted-event loss on an ordered alternating alphabet is proved here. -/
theorem sharp {n : ℕ} (p : Fin (n + 1) → ℝ) (q : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    let loss := fun (P : Finset (Fin (n + 1))) (N : Finset (Fin n)) ↦
      (∑ i,p i)-((∑ i ∈ P,p i)-(∑ i ∈ N,q i))
    ∃ d : ℝ,IsLeast (Set.range p ∪ Set.range q) d ∧
      IsLeast {v : ℝ | ∃ P N,runs P N ≤ (n:ℤ) ∧ v=loss P N} d ∧
      (∀ i,p i=d → runs (univ.erase i) (∅ : Finset (Fin n))=n ∧ loss (univ.erase i) ∅=d) ∧
      (∀ j,q j=d → runs (univ : Finset (Fin (n + 1))) {j}=n ∧ loss univ {j}=d) := by
  classical
  intro loss; let w : Fin (n + 1) ⊕ Fin n → ℝ := Sum.elim p q
  obtain ⟨t,_,minim⟩ := exists_min_image (univ : Finset (Fin (n + 1) ⊕ Fin n)) w univ_nonempty
  let d := w t
  have lo (i : Fin (n + 1)) : d ≤ p i := minim (.inl i) (mem_univ _)
  have hi (j : Fin n) : d ≤ q j := minim (.inr j) (mem_univ _)
  have pos i : runs (univ.erase i) (∅ : Finset (Fin n))=n ∧ loss (univ.erase i) ∅=p i := by
    constructor
    · simp [runs,card_erase_of_mem]
    · have s := sum_erase_add univ p (mem_univ i); dsimp [loss]; simp only [sub_zero]
      linarith only [s]
  have neg j : runs (univ : Finset (Fin (n + 1))) {j}=n ∧ loss univ {j}=q j := by
    simp [runs,loss]; ring
  have attained : (∃ i,p i=d) ∨ ∃ j,q j=d := by cases t with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr j => exact Or.inr ⟨j,rfl⟩
  refine ⟨d,⟨?_,?_⟩,⟨?_,?_⟩,fun i h ↦ h ▸ pos i,fun j h ↦ h ▸ neg j⟩
  · rcases attained with ⟨i,e⟩|⟨j,e⟩
    · exact Or.inl ⟨i,e⟩
    · exact Or.inr ⟨j,e⟩
  · rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact lo i
    · exact hi j
  · rcases attained with ⟨i,e⟩|⟨j,e⟩
    · exact ⟨univ.erase i,∅,(pos i).1.le,e.symm.trans (pos i).2.symm⟩
    · exact ⟨univ,{j},(neg j).1.le,e.symm.trans (neg j).2.symm⟩
  · rintro _ ⟨P,N,budget,rfl⟩; have dec := sum_add_sum_compl P p
    have nonp := sum_nonneg (s := Pᶜ) (fun i _ ↦ hp i)
    have nonq := sum_nonneg (s := N) (fun j _ ↦ hq j)
    dsimp only [loss]
    by_cases full : P=univ
    · have ne : N.Nonempty := by
        by_contra! no; rw [full,no] at budget; simp [runs] at budget
      obtain ⟨j,hj⟩ := ne; have e := single_le_sum (fun j _ ↦ hq j) hj
      linarith only [e,hi j,dec,nonp]
    · have someMissing : ∃ i, i ∉ P := by
        by_contra! h; exact full (eq_univ_of_forall h)
      obtain ⟨i,missing⟩ := someMissing
      have miss := mem_compl.mpr missing
      have e := single_le_sum (fun i _ ↦ hp i) miss; linarith only [e,lo i,dec,nonq]

end MathlibExt.Probability.OneFewerRunTestLoss
