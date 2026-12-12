/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # The pair comparison bill in random-priority selection -/

@[expose] public section
namespace SelectBill
open Finset Equiv

/-- **The rank hull is the smallest interval containing the two keys and the target.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes a model of
randomized computation. Defined here. -/
def hull {n} (k i j : Fin n) := univ.filter (fun x => min k (min i j)≤x ∧ x≤max k (max i j))

/-- **A prefix of pivot requests keeps a key when no processed pivot separates it from the target.**
Both endpoint ranks are included in the separator interval. A pivot equal to the target
ends selection; a pivot already outside the current interval imposes no new cut.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the probabilistic
computation setting. Defined here. -/
abbrev live {n : Nat} (k x : Fin n) (seen : Finset (Fin n)) :=
  ∀ a ∈ seen,(a<k ∧ a<x) ∨ (k<a ∧ x<a)

/-- **Two distinct ranks are billed when the earlier pivot sees both keys still live.**
Each pivot is compared once with every other live key before its cut. The permutation
assigns a priority to each rank, with lower values processed earlier.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes random choices.
Defined here. -/
def billed {n : Nat} (k i j : Fin n) (p : Perm (Fin n)) :=
  let t := min (p i) (p j); let seen := univ.filter (fun a => p a<t)
  decide (live k i seen ∧ live k j seen)

/-- **A processed pivot outside the surviving ranks has no effect.**
A live pivot keeps only keys strictly on the side containing the target. If that pivot
is the target, nothing remains. After any prefix of a pivot order the surviving set
is exactly the set specified by its processed ranks, including for redundant repeats.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the randomized
computation setting. Proved here. -/
theorem scan {n : Nat} (k : Fin n) (log : List (Fin n)) :
    let cut := fun (S : Finset (Fin n)) (a : Fin n) => if a ∈ S then
      S.filter (fun x => (a<k ∧ a<x) ∨ (k<a ∧ x<a)) else S
    log.foldl cut univ=univ.filter (fun x => live k x log.toFinset) := by
  intro cut
  induction log using List.reverseRecOn with
  | nil => simp [live]
  | append_singleton s a ih =>
    rw [List.foldl_append,ih]; simp only [List.foldl_cons,List.foldl_nil]; ext x
    dsimp only [cut]; split_ifs with h
    · simp [live]; tauto
    · simp [live] at h ⊢; grind

/-- **Each pair contributes two divided by its hull size to the mean comparison count.**
The keys are distinct ranks, the desired rank is fixed and all priority permutations
are equally likely. A pair is compared if and only if its earlier key is the earliest
pivot in the entire hull, including the target. Summing the pair contributions gives
the exact expected number of pair comparisons, not an instruction count. Equal ranks
are omitted, so singleton inputs have bill zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives probabilistic
computation. Proved here. -/
theorem mean {n : Nat} (k : Fin n) :
    let P := Perm (Fin n)
    (∀ i j : Fin n,i<j → ∀ p : P,billed k i j p ↔ ∀ h ∈ hull k i j,min (p i) (p j)≤p h) ∧
    (∀ i j : Fin n,i<j → (∑ p : P,if billed k i j p then (1:Rat) else 0)=
      Fintype.card P*(2/(hull k i j).card)) ∧
    (∑ p : P,∑ i : Fin n,∑ j : Fin n,if i<j ∧ billed k i j p then (1:Rat) else 0)=
      Fintype.card P*(∑ i : Fin n,∑ j : Fin n,if i<j then (2:Rat)/(hull k i j).card else 0) := by
  classical
  intro P
  have first (i j : Fin n) (p : P) : billed k i j p ↔ ∀ h ∈ hull k i j,min (p i) (p j)≤p h := by
    simp only [billed,decide_eq_true_eq,live,hull,mem_filter,mem_univ,true_and]; constructor
    · rintro ⟨l,r⟩ x mem; by_contra! less; have a := l x less; have b := r x less; grind
    · intro h; constructor <;> intro a ea <;> by_contra! no
      all_goals have b : min k (min i j)≤a ∧ a≤max k (max i j) := by grind
                have := h a b; omega
  have pair (i j : Fin n) (ij : i<j) :
      (∑ p : P,if billed k i j p then (1:Rat) else 0)=Fintype.card P*(2/(hull k i j).card) := by
    let H := hull k i j
    have im : i ∈ H := by simp [H,hull]
    have jm : j ∈ H := by simp [H,hull]
    let winner (a : Fin n) (p : P) := ∀ b ∈ H,p a≤p b
    let tally (a : Fin n) := ∑ p : P,if winner a p then (1:Rat) else 0
    have tie {a b : Fin n} (am : a ∈ H) (bm : b ∈ H) : tally a=tally b := by
      let tau := Equiv.swap a b
      let E : P ≃ P := { toFun := fun p => tau.trans p
                         invFun := fun p => tau.trans p
                         left_inv := fun p => by ext x; simp [tau]
                         right_inv := fun p => by ext x; simp [tau] }
      have keep (x : Fin n) (xm : x ∈ H) : tau x ∈ H := by
        by_cases xa : x=a <;> by_cases xb : x=b <;> simp_all [tau,Equiv.swap_apply_def]
      dsimp only [tally]; rw [←E.sum_comp (fun p => if winner a p then (1:Rat) else 0)]
      apply sum_congr rfl; intro p _; have eq : winner a (E p) ↔ winner b p := by
        change (∀ x ∈ H,p (tau a)≤p (tau x)) ↔ _; rw [show tau a=b by simp [tau]]; constructor
        · intro h x xm; simpa [tau] using h (tau x) (keep x xm)
        · intro h x xm; exact h _ (keep x xm)
      simp [eq]
    have sumOne (p : P) : (∑ a ∈ H,if winner a p then (1:Rat) else 0)=1 := by
      obtain ⟨a,am,sel⟩ := exists_min_image H p ⟨i,im⟩
      rw [sum_eq_single_of_mem a am]; · exact ite_eq_left sel
      · intro b bm ne; apply ite_eq_right; intro win
        exact ne (p.injective (le_antisymm (win _ am) (sel _ bm)))
    have total : (H.card:Rat)*tally i=Fintype.card P := by
      calc _ = ∑ a ∈ H,tally a := by rw [sum_congr rfl (fun a am => tie am im)]; simp
           _ = ∑ p : P,∑ a ∈ H,if winner a p then 1 else 0 := by dsimp [tally]; rw [sum_comm]
           _ = _ := by simp [sumOne]
    have bill (p : P) : (if billed k i j p then (1:Rat) else 0)=
        (if winner i p then 1 else 0)+(if winner j p then 1 else 0) := by
      have test := first i j p
      by_cases wi : winner i p <;> by_cases wj : winner j p
      · exact (ij.ne (p.injective (le_antisymm (wi j jm) (wj i im)))).elim
      · have h := test.2 (fun a am => (min_le_left ..).trans (wi a am)); simp [h,wi,wj]
      · have h := test.2 (fun a am => (min_le_right ..).trans (wj a am)); simp [h,wi,wj]
      · have no : ¬billed k i j p := by
          intro h; rcases le_total (p i) (p j) with le|le
          · apply wi; simpa [winner,H,min_eq_left le] using test.1 h
          · apply wj; simpa [winner,H,min_eq_right le] using test.1 h
        simp [no,wi,wj]
    simp only [bill,sum_add_distrib]; change tally i+tally j=_; rw [tie jm im]
    have positive : (0:Rat)<H.card := by exact_mod_cast card_pos.mpr ⟨i,im⟩
    change _=Fintype.card P*(2/(H.card:Rat)); field_simp; linarith
  refine ⟨fun i j _ p => first i j p,pair,?_⟩
  rw [sum_comm]; simp only [mul_sum]; apply sum_congr rfl; intro i _
  rw [sum_comm]; apply sum_congr rfl
  intro j _; by_cases ij : i<j
  · simpa only [ij,true_and,ite_true] using pair i j ij
  · simp [ij]

end SelectBill
