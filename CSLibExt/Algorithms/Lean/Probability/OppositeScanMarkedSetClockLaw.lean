/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! # Opposite scans for marked positions on one random layout -/

@[expose] public section
namespace ScanEnds
open Finset

/-- **A pair of end scans misses all marks when every mark lies in the untouched middle.**
The left and right budgets count inspected positions, including the last inspected one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite sampling
choices. The shared layout is local. Defined here. -/
def Miss {n : Nat} (l r : Nat) (S : Finset (Fin n)) := ∀ i ∈ S,l ≤ i.val ∧ i.val+r < n

/-- **The leftmost and rightmost marks specify a joint stopping observation.**
For a singleton mark the reported endpoints coincide; no endpoint is asserted on an empty layout.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite random choices.
The endpoint statistic is local. Defined here. -/
def Ends {n : Nat} (a b : Fin n) (S : Finset (Fin n)) :=
  a ∈ S ∧ b ∈ S ∧ ∀ i ∈ S,a ≤ i ∧ i ≤ b

open scoped Classical in
/-- **The middle population gives joint survival, exact endpoint fibers and optimal coverage.**
There are $k$ uniformly placed marks on $n$ sites. Survival after inspecting $l$ from
the left and $r$ from the right has numerator $\binom{n-l-r}{k}$ for nonoverlapping
scans. Prescribing two different extreme marks leaves $k-2$ marks strictly between
them; coincident extremes leave exactly one possible layout when $k=1$. Under general
left and right prefix charges, a feasible split with maximum coverage minimizes
misses. A smaller coverage ties only for zero marks or if even its larger untouched
middle cannot hold all marks. Counts use the common denominator $\binom nk$ when $k\le n$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies probabilistic
computation paths. This observation law is local. Proved here. -/
theorem clocks (n k : Nat) :
    let W := (univ : Finset (Fin n)).powersetCard k
    let lost := fun l r => (W.filter (Miss l r)).card
    (∀ l r,l+r ≤ n → lost l r=(n-(l+r)).choose k) ∧
    (∀ a b : Fin n,(W.filter (Ends a b)).card=if a=b then (if k=1 then 1 else 0)
      else if a < b ∧ 2 ≤ k then (b.val-a.val-1).choose (k-2) else 0) ∧
    ∀ (L R : Nat → Nat) B,L 0+R 0 ≤ B → ∃ l r,l+r ≤ n ∧ L l+R r ≤ B ∧
      ∀ x y,x+y ≤ n → L x+R y ≤ B → lost l r ≤ lost x y ∧
        (lost l r=lost x y ↔ k=0 ∨ x+y=l+r ∨ n-(x+y) < k) := by
  classical
  intro W lost
  have inside {l r} (le : l+r ≤ n) : lost l r=(n-(l+r)).choose k := by
    let mid := (univ : Finset (Fin n)).filter (fun i => l ≤ i.val ∧ i.val+r < n)
    have eq : W.filter (Miss l r)=mid.powersetCard k := by
      ext S; simp only [W,mem_filter,mem_powersetCard,subset_univ,true_and,Miss,mid]; constructor
      · rintro ⟨sz,h⟩; exact ⟨fun i m => mem_filter.mpr ⟨mem_univ _,h i m⟩,sz⟩
      · rintro ⟨sub,sz⟩; exact ⟨sz,fun i m => (mem_filter.mp (sub m)).2⟩
    have num : mid.card=(Ico l (n-r)).card := by
      apply card_bij (fun i _ => i.val)
      · intro i m; obtain ⟨lo,hi⟩ := (mem_filter.mp m).2; exact mem_Ico.mpr ⟨lo,by omega⟩
      · intro i _ j _; exact Fin.ext
      · intro j jm; obtain ⟨lo,hi⟩ := mem_Ico.mp jm
        exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,lo,by dsimp; omega⟩,rfl⟩
    dsimp only [lost]; rw [eq,card_powersetCard,num,Nat.card_Ico]; congr 1; omega
  refine ⟨fun _ _ h => inside h,?_,?_⟩
  · intro a b; let F := W.filter (Ends a b)
    have spec (S) : S ∈ F ↔ S.card=k ∧ Ends a b S := by simp [F,W]
    by_cases tie : a=b
    · subst b; rw [ite_eq_left rfl]; by_cases one : k=1
      · have eq : F={{a}} := by
          ext S; rw [spec,mem_singleton]; constructor
          · rintro ⟨_,m,_,bounds⟩; apply Subset.antisymm _ (singleton_subset_iff.mpr m)
            intro i im; have h := bounds i im; exact mem_singleton.mpr (le_antisymm h.2 h.1)
          · rintro rfl; simp [Ends,one]
        change F.card=_; rw [eq]; simp [one]
      · rw [ite_eq_right one]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro S sm; obtain ⟨sz,m,_,bounded⟩ := (spec _).1 sm
        have eq : S={a} := Subset.antisymm
          (by intro i im; have h := bounded i im; simp [le_antisymm h.2 h.1])
          (singleton_subset_iff.mpr m); exact one (by simpa [eq] using sz.symm)
    · rw [ite_eq_right tie]; by_cases live : a < b ∧ 2 ≤ k
      · rw [ite_eq_left live,←Fin.card_Ioo a b,←card_powersetCard]
        refine card_bij' (fun S _ => (S.erase a).erase b)
          (fun U _ => insert a (insert b U)) ?_ ?_ ?_ ?_
        · intro S sm; obtain ⟨sz,am,bm,bounds⟩ := (spec S).1 sm; apply mem_powersetCard.mpr
          refine ⟨?_,?_⟩
          · intro i im; obtain ⟨nb,m⟩ := mem_erase.mp im; obtain ⟨na,m⟩ := mem_erase.mp m
            have ⟨lo,hi⟩ := bounds i m
            exact mem_Ioo.mpr ⟨lt_of_le_of_ne lo na.symm,lt_of_le_of_ne hi nb⟩
          · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm tie,bm⟩),card_erase_of_mem am,sz]; omega
        · intro U um; obtain ⟨sub,sz⟩ := mem_powersetCard.mp um
          have no {i} (im : i ∈ U) := mem_Ioo.mp (sub im)
          have na : a ∉ U := fun m => (lt_irrefl a) (no m).1
          have nb : b ∉ U := fun m => (lt_irrefl b) (no m).2
          apply (spec _).2; refine ⟨?_,by simp,by simp,?_⟩
          · rw [card_insert_of_notMem (by simp [tie,na]),card_insert_of_notMem nb,sz]; omega
          · intro i im; simp only [mem_insert] at im; rcases im with rfl|rfl|m
            · exact ⟨le_rfl,live.1.le⟩
            · exact ⟨live.1.le,le_rfl⟩
            · exact ⟨(no m).1.le,(no m).2.le⟩
        · intro S sm; obtain ⟨_,am,bm,_⟩ := (spec S).1 sm; ext i; simp; grind
        · intro U um; obtain ⟨sub,_⟩ := mem_powersetCard.mp um; ext i; simp; grind
      · rw [ite_eq_right live]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro S sm; obtain ⟨sz,am,bm,bd⟩ := (spec S).1 sm
        have sub : {a,b} ⊆ S := insert_subset am (singleton_subset_iff.mpr bm)
        have bound := card_le_card sub; simp [tie] at bound
        exact live ⟨lt_of_le_of_ne (bd b bm).1 tie,by omega⟩
  · intro L R B zero; let C := ((range (n+1)) ×ˢ (range (n+1))).filter
      (fun z => z.1+z.2 ≤ n ∧ L z.1+R z.2 ≤ B)
    have init : (0,0) ∈ C := by simp [C,zero]
    obtain ⟨⟨l,r⟩,m,maximal⟩ := exists_max_image C (fun z => z.1+z.2) ⟨_,init⟩
    obtain ⟨size,cost⟩ := (mem_filter.mp m).2; refine ⟨l,r,size,cost,?_⟩
    intro x y xy bill; have mem : (x,y) ∈ C := by simp [C,xy,bill]; omega
    have bound := maximal _ mem; dsimp at bound
    rw [inside size,inside xy]; refine ⟨Nat.choose_le_choose k (by omega),?_⟩
    constructor
    · intro eq; by_contra! different
      obtain ⟨pos,ne,enough⟩ := different
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
      let j := n-(x+y)-1
      have prev : j+1=n-(x+y) := by dsimp [j]; omega
      have less : n-(l+r) ≤ j := by dsimp [j]; omega
      have inc : 0 < j.choose t := Nat.choose_pos (by dsimp [j]; omega)
      have mono := Nat.choose_le_choose (t+1) less
      have strict : j.choose (t+1) < (j+1).choose (t+1) := by
        rw [Nat.choose_succ_succ]; exact Nat.lt_add_of_pos_left inc
      exact (lt_of_le_of_lt mono strict).ne (by simpa only [prev] using eq)
    · rintro (rfl|e|small)
      · simp
      · rw [e]
      · rw [Nat.choose_eq_zero_of_lt small,Nat.choose_eq_zero_of_lt (by omega)]

end ScanEnds
