/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Priority permutations for a joint lexicographic ranking -/

@[expose] public section
namespace LexFeatures
open Finset

/-- **A priority list compares a pair by its first feature with a nonzero sign.**
A positive sign favors the desired ordering and a negative one reverses it. Equal
rows, with no distinguishing feature, do not satisfy a strict requested comparison.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
choices. The comparison rule is local. Defined here. -/
def favors {I : Type*} (sign : I → Int) : List I → Bool
  | [] => false | i::w => if sign i=0 then favors sign w else decide (0 < sign i)

/-- **Pending comparisons are exactly those tied on every feature already processed.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite computations.
The pending set is local. Defined here. -/
def tied {I J : Type*} (D : Finset J) (s : J → I → Int) (i : I) := D.filter (fun j => s j i=0)

open scoped Classical in
/-- **All working priorities are counted by a recurrence and any safe first feature is extendible.**
Use a single priority order for all requested comparisons. A first feature is safe
if it reverses none of the pending comparisons, and only ties remain for the suffix.
The exact count, divided by the factorial number of orders, is the success probability
of a uniform priority. If the instance is feasible, no safe first choice can destroy
feasibility: move that feature to the front of an existing successful order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random paths.
The census and safe-choice theorem are local. Proved here. -/
theorem priorities {I J : Type*} [DecidableEq I] [DecidableEq J] (s : J → I → Int) :
    let good := fun (U : Finset I) (D : Finset J) => U.toList.permutations.toFinset.filter
      (fun w => ∀ j ∈ D,favors (s j) w=true)
    (∀ D,(good ∅ D).card=if D=∅ then 1 else 0) ∧ ∀ U D,U.Nonempty →
      let safe := U.filter (fun i => ∀ j ∈ D,0 ≤ s j i)
      (good U D).card=∑ i ∈ safe,(good (U.erase i) (tied D s i)).card ∧
      ((good U D).Nonempty → ∀ i ∈ safe,(good (U.erase i) (tied D s i)).Nonempty) := by
  classical
  intro good
  have mem U D w : w ∈ good U D ↔ w.Nodup ∧ w.toFinset=U ∧ ∀ j ∈ D,favors (s j) w=true := by
    simp only [good,mem_filter,List.mem_toFinset,List.mem_permutations]; constructor
    · rintro ⟨p,h⟩
      exact ⟨p.nodup_iff.mpr (Finset.nodup_toList _),by ext i; simpa using (p.mem_iff (a:=i)),h⟩
    · rintro ⟨nd,eq,h⟩; refine ⟨(List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).2 ?_,h⟩
      intro i; simp only [mem_toList,←eq,List.mem_toFinset]
  have remove i (f : I → Int) (z : f i=0) (w : List I) : favors f (w.erase i)=favors f w := by
    induction w with
    | nil => rfl
    | cons x w ih => by_cases eq : x=i
                     · subst x; simp [favors,z]
                     · simp [List.erase_cons_tail,eq,favors,ih]
  constructor
  · intro D; by_cases e : D=∅
    · subst D; simp [good]
    · have h : good ∅ D=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro w wm; obtain ⟨_,eq,ok⟩ := (mem ..).1 wm
        have we : w=[] := by cases w <;> simp_all
        obtain ⟨j,jm⟩ := nonempty_iff_ne_empty.mpr e; simpa [we,favors] using ok j jm
      simp [e,h]
  · intro U D non safe; let parts := fun i => (good (U.erase i) (tied D s i)).image (i::·)
    have eq : good U D=safe.biUnion parts := by
      ext w; rw [mem,mem_biUnion]; constructor
      · rintro ⟨nd,eq,ok⟩; cases w with
        | nil => exact (non.ne_empty eq.symm).elim
        | cons i w =>
          have im : i ∈ U := eq ▸ by simp
          have sv : w.toFinset=U.erase i := by
            rw [←eq,List.toFinset_cons,erase_insert (by simpa using (List.nodup_cons.mp nd).1)]
          refine ⟨i,mem_filter.mpr ⟨im,?_⟩,
            mem_image.mpr ⟨w,(mem ..).2 ⟨(List.nodup_cons.mp nd).2,sv,?_⟩,rfl⟩⟩
          · intro j jm; have h := ok j jm; by_contra! neg; simp [favors,neg.ne,neg.not_gt] at h
          · intro j jm; obtain ⟨m,z⟩ := mem_filter.mp jm; simpa [favors,z] using ok j m
      · rintro ⟨i,im,h⟩; obtain ⟨w,wm,rfl⟩ := mem_image.mp h; obtain ⟨nd,sv,ok⟩ := (mem ..).1 wm
        obtain ⟨iu,clean⟩ := mem_filter.mp im
        refine ⟨List.nodup_cons.mpr ⟨fun m => notMem_erase _ _ (sv ▸ List.mem_toFinset.mpr m),nd⟩,
          by simp [sv,insert_erase iu],?_⟩; intro j jm; have le := clean j jm
        by_cases z : s j i=0
        · simpa [favors,z] using ok j (mem_filter.mpr ⟨jm,z⟩)
        · simp [favors,z,lt_of_le_of_ne le (Ne.symm z)]
    have dis : (↑safe : Set I).PairwiseDisjoint parts := by
      intro i _ j _ ne; apply disjoint_left.mpr; intro w m h
      obtain ⟨x,_,rfl⟩ := mem_image.mp m; obtain ⟨x,_,e⟩ := mem_image.mp h
      exact ne (List.cons.inj e).1.symm
    refine ⟨?_,?_⟩
    · rw [eq,card_biUnion dis]; exact sum_congr rfl (fun _ _ =>
        card_image_of_injective _ List.cons_injective)
    rintro ⟨w,wm⟩ i im; obtain ⟨nd,sv,ok⟩ := (mem ..).1 wm
    have iw : i ∈ w := List.mem_toFinset.mp (sv ▸ (mem_filter.mp im).1)
    refine ⟨w.erase i,(mem ..).2 ⟨nd.erase i,?_,?_⟩⟩
    · have e := List.perm_cons_erase iw; have no := (List.nodup_cons.mp (e.nodup_iff.mp nd)).1
      rw [←sv]; ext j; simp only [mem_erase,List.mem_toFinset]; by_cases ji : j=i
      · subst j; simp [no]
      · simp [ji]
    · intro j jm; have h := mem_filter.mp jm; rw [remove _ _ h.2]; exact ok _ h.1

end LexFeatures
