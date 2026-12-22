/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Constant-weight edits of pairwise agreement margins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and agreement, pp. 132–134. Vadhan treats coordinate disagreements of
received words. This balanced exchange model and its exact three-count cost are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WeightPreservingRivalReachability
open Finset

/-- **Rival's binary agreement advantage for three groups of sites.** Index zero
means only the rival predicts one, index one means the opposite, and index two means
agreement between candidates. The counts $u$ locate received ones and $n$ counts all sites.
This uses the unnormalized agreement margin, not a relative distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and agreement, pp. 132–134. Vadhan compares codewords by their proportion of
matching coordinates. The signed integer margin is defined here. -/
def margin (n u : Fin 3 → ℕ) : ℤ := 2*(u 0:ℤ)-n 0+n 1-2*(u 1:ℤ)

private theorem realize {I : Type*} [DecidableEq I] (A O : Finset I) (sub : O ⊆ A)
    (k : ℕ) (bound : k ≤ A.card) : ∃ T ⊆ A,T.card=k ∧ (O\T).card=O.card-k := by
  rcases le_total k O.card with small|big
  · obtain ⟨T,ht,size⟩ := exists_subset_card_eq small
    exact ⟨T,ht.trans sub,size,by rw [card_sdiff_of_subset ht,size]⟩
  · obtain ⟨T,ht,inc,size⟩ := exists_subsuperset_card_eq sub big bound
    exact ⟨T,inc,size,by simp [sdiff_eq_empty_iff_subset.mpr ht,Nat.sub_eq_zero_of_le big]⟩

/-- **Three one-counts decide reachability of a rival margin under binary exchanges.**
Treat the three disjoint site groups as separate copies of their finite sets. Initially the
ones in each group form a subset of its capacity. Candidate edits preserve total weight;
an exchange pairs one removed one with one new one. At prescribed feasible group counts
the minimum number of exchanges is the sum of their shortfalls below the initial counts.
Consequently the sharp rival-margin budget test needs only three integers, not the words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and agreement, pp. 132–134. Vadhan defines relative Hamming agreement. The
three-group balanced edit criterion and a minimum-cost realization are proved here. -/
theorem criterion {I : Type*} [DecidableEq I] (A O : Fin 3 → Finset I)
    (sub : ∀ i, O i ⊆ A i) (budget : ℕ) (goal : ℤ) :
    let n := fun i ↦ (A i).card; let r := fun i ↦ (O i).card
    let cost := fun T : Fin 3 → Finset I ↦ ∑ i,(O i\T i).card
    (∀ u : Fin 3 → ℕ,(∀ i,u i ≤ n i) → (∑ i,u i)=(∑ i,r i) →
      (∃ T : Fin 3 → Finset I,(∀ i,T i⊆A i ∧ (T i).card=u i) ∧
        cost T=(∑ i, (r i-u i)) ∧ (∑ i,(T i\O i).card)=cost T)) ∧
      ((∃ T : Fin 3 → Finset I,(∀ i,T i⊆A i) ∧ (∑ i,(T i).card)=(∑ i,r i) ∧
        cost T ≤ budget ∧ goal ≤ margin n (fun i ↦ (T i).card)) ↔
        ∃ u : Fin 3 → ℕ,(∀ i,u i ≤ n i) ∧ (∑ i,u i)=(∑ i,r i) ∧
          (∑ i, (r i-u i)) ≤ budget ∧ goal ≤ margin n u) := by
  classical
  intro n r cost
  have best (u : Fin 3 → ℕ) (cap : ∀ i,u i ≤ n i) (total : (∑ i,u i)=(∑ i,r i)) :
      ∃ T : Fin 3 → Finset I,(∀ i,T i⊆A i ∧ (T i).card=u i) ∧
        cost T=(∑ i, (r i-u i)) ∧ (∑ i,(T i\O i).card)=cost T := by
    choose T inc sz diff using fun i ↦ realize (A i) (O i) (sub i) (u i) (cap i)
    refine ⟨T,fun i ↦ ⟨inc i,sz i⟩,sum_congr rfl (fun i _ ↦ diff i),?_⟩
    have ex i : (T i\O i).card+(O i).card=(O i\T i).card+u i := by
      have a := card_sdiff_add_card_inter (T i) (O i)
      have b := card_sdiff_add_card_inter (O i) (T i)
      rw [inter_comm] at b; rw [← sz i]; omega
    have all := sum_congr (s₁ := univ) rfl (fun i _ ↦ ex i)
    simp only [sum_add_distrib] at all; dsimp only [r] at total; rw [total] at all
    exact Nat.add_right_cancel all
  refine ⟨best,⟨?_,?_⟩⟩
  · rintro ⟨T,inc,weight,price,win⟩
    refine ⟨fun i ↦ (T i).card,fun i ↦ card_le_card (inc i),weight,le_trans ?_ price,win⟩
    apply sum_le_sum; intro i _; dsimp [r]
    have := card_le_card_sdiff_add_card (s := O i) (t := T i)
    omega
  · rintro ⟨u,cap,total,price,win⟩; obtain ⟨T,inc,eq,_⟩ := best u cap total
    have sz : (fun i ↦ (T i).card)=u := funext fun i ↦ (inc i).2
    exact ⟨T,fun i ↦ (inc i).1,by change (∑ i,(fun i ↦ (T i).card) i)=_; rwa [sz],
      eq.le.trans price,by rwa [sz]⟩

end MathlibExt.InformationTheory.WeightPreservingRivalReachability
