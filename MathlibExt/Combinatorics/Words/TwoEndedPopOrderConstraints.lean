/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Initial deque orders behind a distinct-key end-pop log -/

@[expose] public section
namespace DequeSide
open Finset

/-- **A pop log can remove its next key from either end of the hidden list.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite sequences. The two-ended readout is local. Defined here. -/
inductive Pops {A : Type*} : List A → List A → Prop
  | empty : Pops [] []
  | left {a l w} : Pops l w → Pops (a::l) (a::w)
  | right {a l w} : Pops l w → Pops (a::l) (w++[a])

/-- **The side count gives the number of placements of the earliest remaining key.**
A comparison requiring a later key to follow this one forbids placement on the
right; a comparison in the opposite direction forbids placement on the left. With
nothing later, the two end choices give the same list and are counted once.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered positions. The constrained placement count is local. Defined here. -/
def choices {A : Type*} (R : A → A → Bool) (a : A) (l : List A) :=
  if l.isEmpty then 1 else (decide (∀ b ∈ l,R b a=false)).toNat+(decide (∀ b ∈ l,R a b=false)).toNat

/-- **The side counts multiply to give exactly the number of compatible initial orders.**
The pop log has no repeated key. An ordered pair in the supplied comparison relation
requires its first member to occur earlier when both names occur. Comparisons are
between distinct names. Thus conflicting forced sides give zero orders, and each
unforced key other than the last doubles the number.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered words. The inverse count and feasibility test are local. Proved here. -/
theorem census {A : Type*} (R : A → A → Bool) (log : List A) (nd : log.Nodup) :
    ∃ U : Finset (List A),(∀ w,w ∈ U ↔ Pops log w ∧ w.Pairwise (fun a b => R b a=false)) ∧
      U.card=(log.tails.map (fun s => match s with | [] => 1 | a::t => choices R a t)).prod := by
  classical
  have perm {l w : List A} (h : Pops l w) : w.Perm l := by
    induction h with
    | empty => rfl
    | left _ ih => exact .cons _ ih
    | @right a l w _ ih =>
      exact (List.perm_append_comm (l₁:=w) (l₂:=[a])).trans (by simpa using ih.cons a)
  induction log with
  | nil => refine ⟨{[]},?_,by simp⟩; intro w; constructor
           · intro m; rw [mem_singleton.mp m]; exact ⟨.empty,by simp⟩
           · rintro ⟨h,_⟩; cases h; simp
  | cons a l ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd; obtain ⟨U,mem,size⟩ := ih tail
    let L := if ∀ b ∈ l,R b a=false then U.image (a::·) else ∅
    let B := if ∀ b ∈ l,R a b=false then U.image (·++[a]) else ∅
    have sides w : w ∈ L ∪ B ↔ Pops (a::l) w ∧ w.Pairwise (fun i j => R j i=false) := by
      constructor
      · intro m; rcases mem_union.mp m with left|right
        · dsimp only [L] at left; split_ifs at left with h
          · obtain ⟨v,vm,rfl⟩ := mem_image.mp left; obtain ⟨p,ok⟩ := (mem v).1 vm
            exact ⟨.left p,List.pairwise_cons.mpr ⟨fun b bm => h _ ((perm p).mem_iff.mp bm),ok⟩⟩
          · simp at left
        · dsimp only [B] at right
          split_ifs at right with h
          · obtain ⟨v,vm,rfl⟩ := mem_image.mp right; obtain ⟨p,ok⟩ := (mem v).1 vm
            refine ⟨.right p,List.pairwise_append.mpr ⟨ok,by simp,?_⟩⟩
            intro i im j jm; obtain rfl := List.mem_singleton.mp jm
            exact h i ((perm p).mem_iff.mp im)
          · simp at right
      · rintro ⟨p,ok⟩; cases p with
        | left h => obtain ⟨al,tail'⟩ := List.pairwise_cons.mp ok
                    apply mem_union_left; dsimp [L]
                    rw [ite_eq_left (fun i m => al i ((perm h).mem_iff.mpr m))]
                    exact mem_image_of_mem _ ((mem _).2 ⟨h,tail'⟩)
        | right h => obtain ⟨tl,_,ar⟩ := List.pairwise_append.mp ok
                     apply mem_union_right; dsimp [B]
                     rw [ite_eq_left (fun i m => ar i ((perm h).mem_iff.mpr m) a (by simp))]
                     exact mem_image_of_mem _ ((mem _).2 ⟨h,tl⟩)
    refine ⟨L ∪ B,sides,?_⟩
    rw [List.tails_cons,List.map_cons,List.prod_cons]; change _=choices R a l*_
    by_cases ne : l=[]
    · subst l
      have u : U={[]} := by
        ext v; rw [mem]; constructor
        · rintro ⟨p,_⟩; cases p; simp
        · intro m; rw [mem_singleton.mp m]; exact ⟨.empty,by simp⟩
      simp [L,B,u,choices]
    · have dis : Disjoint L B := by
        apply disjoint_left.mpr; intro w left right
        dsimp only [L] at left; dsimp only [B] at right
        split_ifs at left right <;> try contradiction
        obtain ⟨v,vm,e⟩ := mem_image.mp left; obtain ⟨z,zm,f⟩ := mem_image.mp right
        obtain ⟨p,_⟩ := (mem _).1 zm
        cases z with
        | nil => exact ne ((perm p).symm.eq_nil)
        | cons b z =>
          have eq := List.cons.inj (e.trans f.symm)
          exact absent ((perm p).mem_iff.mp (by simp [eq.1]))
      rw [card_union_of_disjoint dis,←size]
      have inj : Function.Injective (fun w : List A => w++[a]) := fun _ _ e =>
        List.append_cancel_right e
      have side (P : Prop) [Decidable P] (g : List A → List A) (hi : Function.Injective g) :
          (if P then U.image g else ∅).card=(decide P).toNat*U.card := by
        by_cases h : P <;> simp [h,card_image_of_injective U hi]
      dsimp only [L,B]; rw [side _ _ List.cons_injective,side _ _ inj,choices]
      simp [ne,add_mul]

end DequeSide
