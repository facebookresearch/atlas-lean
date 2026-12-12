/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! # Priority permutations producing one specified greedy packing -/

@[expose] public section
namespace GreedyPack
open Finset

/-- **An arrival is kept exactly if no previously kept site is its neighbor.**
The starting set is supplied separately so that the scan can resume after a prefix.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the probabilistic
computation setting. Defined here. -/
def scan {A : Type*} [DecidableEq A] (edge : A → A → Bool) (B : Finset A) : List A → Finset A
  | [] => B | x::s => scan edge (if ∃ y ∈ B,edge y x then B else insert x B) s

/-- **A legal order for a target has an earlier target neighbor for each omitted site.**
The initial prefix set contains the target sites already processed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the setting for random
choices. Defined here. -/
def Admits {A : Type*} [DecidableEq A] (edge : A → A → Bool) (T : Finset A) (B : Finset A) :
    List A → Prop
  | [] => True
  | x::s => (x ∈ T ∨ ∃ y ∈ B,edge y x) ∧ Admits edge T (if x ∈ T then insert x B else B) s

/-- **The order count chooses each eligible first unprocessed site once.**
Start the recursion with as many steps as unprocessed sites. A target member is eligible,
as is any excluded site with an earlier target neighbor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes random choices.
Defined here. -/
def ways {A : Type*} [DecidableEq A] (edge : A → A → Bool) (T : Finset A) :
    Nat → Finset A → Finset A → Nat
  | 0,_,_ => 1
  | k+1,B,S => ∑ x ∈ S,if x ∈ T ∨ ∃ y ∈ B,edge y x then
      ways edge T k (if x ∈ T then insert x B else B) (S.erase x) else 0

private def family {A : Type*} [DecidableEq A] (edge : A → A → Bool) (T : Finset A) :
    Nat → Finset A → Finset A → Finset (List A)
  | 0,_,_ => {[]}
  | k+1,B,S => S.biUnion fun x => if x ∈ T ∨ ∃ y ∈ B,edge y x then
      (family edge T k (if x ∈ T then insert x B else B) (S.erase x)).image (List.cons x) else ∅

/-- **Independence and an earlier neighbor for each rejection characterize greedy outputs.**
For a finite population, a symmetric loopless conflict relation and a target subset,
a complete priority order yields the target precisely when it is independent and each
excluded site has an earlier target neighbor. The number of such full permutations is
zero for a nonindependent target and otherwise equals the subset recurrence. A uniform
permutation gives each counted order the same mass, including for an empty population.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies probabilistic
choices, not this graph process. Proved here. -/
theorem count {A : Type*} [DecidableEq A] (edge : A → A → Bool) (sym : ∀ a b, edge a b = edge b a)
    (loop : ∀ a, edge a a = false) (S T : Finset A) (sub : T ⊆ S) :
    let independent := fun B : Finset A => ∀ x ∈ B,∀ y ∈ B,edge x y=false
    (∀ w : List A,w.Nodup → w.toFinset=S →
      (scan edge ∅ w=T ↔ independent T ∧ Admits edge T ∅ w)) ∧
    ∃ P : Finset (List A),(∀ w,w ∈ P ↔ w.Nodup ∧ w.toFinset=S ∧ scan edge ∅ w=T) ∧
      P.card=(if independent T then ways edge T S.card ∅ S else 0) := by
  classical
  intro independent
  have scope (B : Finset A) (w : List A) : B ⊆ scan edge B w ∧ scan edge B w ⊆ B ∪ w.toFinset := by
    induction w generalizing B with
    | nil => simp [scan]
    | cons a w ih => simp only [scan]; split_ifs with e
                     · have z := ih B; grind [List.toFinset_cons]
                     · have z := ih (insert a B); grind [List.toFinset_cons]
  have ind (B : Finset A) (h : independent B) (w : List A) : independent (scan edge B w) := by
    induction w generalizing B with
    | nil => exact h
    | cons a w ih => rw [scan]; apply ih; split_ifs with e; · exact h
                     intro x xm y ym; rcases mem_insert.mp xm with rfl|xm <;>
                       rcases mem_insert.mp ym with rfl|ym <;> grind
  have core (w : List A) (B : Finset A) (indT : independent T) (nd : w.Nodup)
      (bt : B ⊆ T) (all' : T ⊆ B ∪ w.toFinset) (dis : Disjoint B w.toFinset) :
      scan edge B w=T ↔ Admits edge T B w := by
    induction w generalizing B with
    | nil => have t : B=T := Subset.antisymm bt (by simpa using all'); simp [scan,Admits,t]
    | cons a w ih =>
      obtain ⟨an,nw⟩ := List.nodup_cons.mp nd; have ab : a ∉ B := by
        intro am; exact disjoint_left.mp dis am (by simp)
      by_cases at' : a ∈ T
      · have clear' : ¬∃ y ∈ B,edge y a=true := by rintro ⟨y,ym,e⟩; simp [indT y (bt ym) a at'] at e
        simp only [scan,ite_eq_right clear',Admits,at',true_or,true_and,ite_true]
        apply ih _ nw (insert_subset at' bt)
        · simpa [insert_union,union_insert] using all'
        · apply disjoint_insert_left.mpr; exact ⟨by simpa using an,
            dis.mono_right (by simp)⟩
      · by_cases e : ∃ y ∈ B,edge y a=true
        · simp only [scan,Admits,at',false_or,e,true_and,ite_false]
          apply ih _ nw bt
          · intro x xm; have xv := all' xm; simp at xv ⊢; grind
          · exact dis.mono_right (by simp)
        · simp only [scan,Admits,at',false_or,e,false_and,ite_false,iff_false]
          intro eq; exact at' (eq ▸ (scope (insert a B) w).1 (mem_insert_self ..))
  have full (w) (nd : w.Nodup) (e : w.toFinset=S) :
      scan edge ∅ w=T ↔ independent T ∧ Admits edge T ∅ w := by
    have incl : T ⊆ (∅ : Finset A) ∪ w.toFinset := by simpa [e] using sub
    constructor
    · intro eq; have h := eq ▸ ind ∅ (by simp [independent]) w
      exact ⟨h,(core w ∅ h nd (empty_subset _) incl (by simp)).1 eq⟩
    · rintro ⟨h,ok⟩; exact (core w ∅ h nd (empty_subset _) incl (by simp)).2 ok
  have correct (k) (s B : Finset A) (sz : s.card=k) (w : List A) :
      w ∈ family edge T k B s ↔ (w.Nodup ∧ w.toFinset=s) ∧ Admits edge T B w := by
    induction k generalizing s B w with
    | zero => have e := card_eq_zero.mp sz; subst s; cases w <;> simp [family,Admits]
    | succ k ih => cases w with
      | nil => simp only [family,mem_biUnion,List.nodup_nil,List.toFinset_nil,true_and,
                 Admits,and_true]
               have ne : ∅≠s := by intro e; rw [←e] at sz; simp at sz
               simp only [ne,iff_false,not_exists,not_and]; intro x _; split_ifs <;> simp
      | cons a w =>
        rw [family,mem_biUnion]; constructor
        · rintro ⟨x,xm,m⟩; by_cases good : x ∈ T ∨ ∃ y ∈ B,edge y x=true
          case neg => simp [good] at m
          rw [ite_eq_left good] at m
          obtain ⟨z,zm,eq⟩ := mem_image.mp m; cases eq
          obtain ⟨⟨nd,se⟩,ok⟩ := (ih _ _ (by simp [card_erase_of_mem xm,sz]) _).1 zm
          exact ⟨⟨List.nodup_cons.mpr ⟨by simp [←List.mem_toFinset,se],nd⟩,
            by simp [se,xm]⟩,good,ok⟩
        · rintro ⟨⟨nd,eq⟩,good,ok⟩; have am : a ∈ s := eq ▸ (by simp)
          refine ⟨a,am,?_⟩; rw [ite_eq_left good]; apply mem_image.mpr; refine ⟨w,?_,rfl⟩
          apply (ih _ _ (by simp [card_erase_of_mem am,sz]) _).2
          exact ⟨⟨(List.nodup_cons.mp nd).2,by simp [←eq,(List.nodup_cons.mp nd).1]⟩,ok⟩
  have tally (k) (B s : Finset A) : (family edge T k B s).card=ways edge T k B s := by
    induction k generalizing B s with
    | zero => simp [family,ways]
    | succ k ih => rw [family,ways,card_biUnion]; swap
                   · intro x _ y _ ne; apply disjoint_left.mpr; intro w m h
                     dsimp only at m h; split_ifs at m h <;> simp_all [mem_image] <;> grind
                   · apply sum_congr rfl; intro x _; split_ifs <;>
                       simp [card_image_of_injective _ List.cons_injective,ih]
  refine ⟨full,?_⟩; by_cases h : independent T
  · refine ⟨family edge T S.card ∅ S,?_,by simp [h,tally]⟩; intro w; rw [correct _ _ _ rfl]
    constructor
    · rintro ⟨⟨nd,sz⟩,ok⟩; exact ⟨nd,sz,(full w nd sz).2 ⟨h,ok⟩⟩
    · rintro ⟨nd,sz,eq⟩; exact ⟨⟨nd,sz⟩,((full w nd sz).1 eq).2⟩
  · refine ⟨∅,?_,by simp [h]⟩; intro w; simp only [notMem_empty,false_iff,not_and]
    intro nd e eq; exact h ((full w nd e).1 eq).1

end GreedyPack
