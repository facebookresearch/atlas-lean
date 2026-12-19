/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Strict Hamming preference votes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where
words disagree. The one-bit swing test and the inverse for strict preference observations are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.StrictNearestWordVotes
open Finset
variable {I : Type*} [Fintype I]

/-- **Strict preference for the first of two binary words.** On sites where the candidates
agree their Hamming losses cancel. The first is strictly nearer exactly when it matches
more than half the remaining sites. A tie returns false, as does a strict loss.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where
words disagree. This strict comparison of two binary candidates is defined here. -/
def prefers (x y r : I → Bool) :=
  let D := univ.filter (fun i ↦ x i≠y i)
  D.card < 2*(D.filter (fun i ↦ r i=x i)).card

omit [Fintype I] in
private theorem swing (D : Finset I) (x : I → Bool) (i : I) (b : Bool) [DecidableEq I] :
    let vote := fun r : I → Bool ↦ D.card < 2*(D.filter (fun j ↦ r j=x j)).card
    (∃ r : I → Bool,vote (Function.update r i b) ∧ ¬vote (Function.update r i (!b))) ↔
      i∈D ∧ x i=b := by
  intro vote
  constructor
  · rintro ⟨r,on,off⟩; by_contra bad
    have incl : D.filter (fun j ↦ Function.update r i b j=x j) ⊆
        D.filter (fun j ↦ Function.update r i (!b) j=x j) := by
      intro j hj; obtain ⟨mem,matchBit⟩ := mem_filter.mp hj; refine mem_filter.mpr ⟨mem,?_⟩
      by_cases eq : j=i
      · subst j; rw [Function.update_self] at matchBit; exact (bad ⟨mem,matchBit.symm⟩).elim
      · simpa only [Function.update_of_ne eq] using matchBit
    exact off (lt_of_lt_of_le on (Nat.mul_le_mul_left 2 (card_le_card incl)))
  · rintro ⟨mem,rfl⟩; have ne := card_pos.mpr ⟨i,mem⟩
    have room : D.card/2 ≤ (D.erase i).card := by rw [card_erase_of_mem mem]; omega
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq room
    let r := fun j ↦ if j∈T then x j else !(x j)
    have it : i∉T := fun h ↦ (mem_erase.mp (sub h)).1 rfl
    have cmp j : r j=x j ↔ j∈T := by by_cases h : j∈T <;> simp [r,h]
    have s (v : Bool) : D.filter (fun j ↦ Function.update r i v j=x j)=
        if v=x i then insert i T else T := by
      ext j; by_cases ji : j=i
      · subst j; by_cases eq : v=x i <;> simp [eq,mem,it]
      · by_cases eq : v=x i <;> simp only [mem_filter,Function.update_of_ne ji,cmp,eq,↓reduceIte,
          mem_insert,ji,false_or] <;> exact and_iff_right_of_imp (fun h ↦ (mem_erase.mp (sub h)).2)
    refine ⟨r,?_,?_⟩
    · dsimp only [vote]; rw [s,ite_eq_left rfl,card_insert_of_notMem it,sz]; omega
    · dsimp only [vote]; rw [s,ite_eq_right (by cases x i <;> decide),sz]; omega

/-- **A strict Hamming vote reveals every oriented disagreement and nothing else.**
For two pairs of binary reference words on a finite index set, all yes/no answers agree
precisely when the pairs disagree on the same sites and the first reference has the same
bit there in both pairs. The recovery includes comparisons with ties counted as no and
constant-no experiments obtained from identical references.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan treats decoding through Hamming distance.
The classification using only strict votes rather than distances is proved here. -/
theorem fibers (x y u v : I → Bool) : (∀ r,prefers x y r ↔ prefers u v r) ↔
    (∀ i,(x i≠y i ↔ u i≠v i)) ∧ ∀ i,x i≠y i → x i=u i := by
  classical
  let D := univ.filter (fun i ↦ x i≠y i); let E := univ.filter (fun i ↦ u i≠v i)
  constructor
  · intro eq
    have bit i b : (i∈D ∧ x i=b) ↔ (i∈E ∧ u i=b) := by
      have d := swing D x i b; have e := swing E u i b
      dsimp only at d e; rw [← d,← e]; apply exists_congr; intro r
      exact and_congr (eq _) (not_congr (eq _))
    have active i : (i∈D ↔ i∈E) := ⟨fun h ↦ ((bit i (x i)).mp ⟨h,rfl⟩).1,
      fun h ↦ ((bit i (u i)).mpr ⟨h,rfl⟩).1⟩
    exact ⟨fun i ↦ by simpa [D,E] using active i,fun i h ↦
      ((bit i (x i)).mp ⟨by simpa [D] using h,rfl⟩).2.symm⟩
  · rintro ⟨act,val⟩ r; have e : D=E := by ext i; simpa [D,E] using act i
    change D.card < 2*(D.filter (fun i ↦ r i=x i)).card ↔ _
    have f : D.filter (fun i ↦ r i=x i)=E.filter (fun i ↦ r i=u i) := by
      ext i; rw [← e]; by_cases hi : i∈D
      · simp [hi,val i (by simpa [D] using hi)]
      · simp [hi]
    rw [f,e]; rfl

end MathlibExt.InformationTheory.StrictNearestWordVotes
