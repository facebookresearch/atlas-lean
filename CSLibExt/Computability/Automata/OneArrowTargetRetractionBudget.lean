/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Exact target images for one-arrow automata -/

@[expose] public section
namespace ArrowImage
open Finset Relation

/-- **Each letter redirects its one source state and leaves every other state fixed.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic runs. The one-arrow alphabet is local. Defined here. -/
def run {Q : Type*} [DecidableEq Q] : List (Q × Q) → Q → Q
  | [],x => x | (a,b)::w,x => run w (if x=a then b else x)

/-- **Pointwise paths into the target suffice for a single shortest word fixing that target.**
All states of a finite automaton start occupied. A directed edge specifies an
available one-arrow letter. The desired image is a set of named states, not only
a cardinality. The least word length is the population outside the target; the
same length is attainable even if no target state is allowed to move. No strong
connectivity, symmetry, or common destination for the vertex paths is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
state updates. The common-word retraction and sharp budget are local. Proved here. -/
theorem target {Q : Type*} [Fintype Q] [DecidableEq Q] (E : Q → Q → Prop) (S : Finset Q) :
    let legal := fun w : List (Q × Q) => ∀ e ∈ w,E e.1 e.2
    let fits := fun w => legal w ∧ univ.image (run w)=S
    ( (∃ w,fits w) ↔ ∀ x,∃ y ∈ S,ReflTransGen E x y ) ∧
      ((∀ x,∃ y ∈ S,ReflTransGen E x y) →
        (∃ w,fits w ∧ w.length=Fintype.card Q-S.card ∧ ∀ x ∈ S,run w x=x) ∧
        IsLeast {k | ∃ w,fits w ∧ w.length=k} (Fintype.card Q-S.card)) := by
  classical
  intro legal fits
  have trace w (ok : legal w) x : ReflTransGen E x (run w x) := by
    induction w generalizing x with
    | nil => exact .refl
    | cons e w ih => obtain ⟨a,b⟩ := e; have go := ih (fun f m => ok f (by simp [m]))
                     by_cases eq : x=a
                     · subst x; simpa [run] using (go b).head (ok (a,b) (by simp))
                     · simpa [run,eq] using go x
  have lower w (P : Finset Q) : P.card≤(P.image (run w)).card+w.length := by
    induction w generalizing P with
    | nil => simp [run]
    | cons e w ih =>
      obtain ⟨a,b⟩ := e; let f := fun x : Q => if x=a then b else x
      have sub : P.erase a ⊆ P.image f := by
        intro x m; obtain ⟨ne,h⟩ := mem_erase.mp m
        exact mem_image.mpr ⟨x,h,by simp [f,ne]⟩
      have small := card_le_card sub; have bnd := ih (P.image f)
      rw [image_image] at bnd; change P.card≤(P.image (run w ∘ f)).card+(w.length+1)
      by_cases am : a ∈ P
      · rw [card_erase_of_mem am] at small; have := card_pos.mpr ⟨a,am⟩; omega
      · rw [erase_eq_of_notMem am] at small; omega
  have snoc w (a b x : Q) : run (w++[(a,b)]) x=(if run w x=a then b else run w x) := by
    induction w generalizing x with | nil => rfl | cons c w ih => cases c; exact ih _
  have build (k : Nat) (T : Finset Q) (sz : (univ \ T).card=k)
      (paths : ∀ x,∃ y ∈ T,ReflTransGen E x y) :
      ∃ w,legal w ∧ univ.image (run w)=T ∧ w.length=k ∧ ∀ x ∈ T,run w x=x := by
    induction k generalizing T with
    | zero =>
      have e : T=univ := by ext i; have z := card_eq_zero.mp sz; simp_all [Finset.ext_iff]
      subst T; exact ⟨[],by simp [legal],by simp [run],rfl,by simp [run]⟩
    | succ k ih =>
      obtain ⟨x,xm⟩ := card_pos.mp (show 0<(univ \ T).card by omega)
      have xn := (mem_sdiff.mp xm).2; obtain ⟨y,ym,walk⟩ := paths x
      have edge : ∃ a ∉ T,∃ b ∈ T,E a b := by
        by_contra! none
        have avoid z (h : ReflTransGen E x z) : z ∉ T := by
          induction h with
          | refl => exact xn
          | tail _ step hyp => exact fun m => none _ hyp _ m step
        exact avoid y walk ym
      obtain ⟨a,an,b,bm,ab⟩ := edge; let U := insert a T
      have comp : univ \ U=(univ \ T).erase a := by ext; simp [U]
      have ku : (univ \ U).card=k := by rw [comp,card_erase_of_mem (by simp [an]),sz]; omega
      obtain ⟨w,ok,img,len,fix⟩ := ih U ku (fun z => by
        obtain ⟨t,tm,walk⟩ := paths z; exact ⟨t,mem_insert_of_mem tm,walk⟩)
      have ne : b≠a := fun e => an (e ▸ bm)
      have land : U.image (fun i => if i=a then b else i)=T := by
        ext i; simp only [U,mem_image,mem_insert]; constructor
        · rintro ⟨j,m,eq⟩; split_ifs at eq <;> grind
        · intro m; exact ⟨i,Or.inr m,by simp [show i≠a from fun e => an (e ▸ m)]⟩
      refine ⟨w++[(a,b)],?_,?_,by simp [len],?_⟩
      · intro e m; rcases List.mem_append.mp m with h|h
        · exact ok _ h
        · obtain rfl := List.mem_singleton.mp h; exact ab
      · have funEq : run (w++[(a,b)])=(fun i => if i=a then b else i) ∘ run w := funext (snoc w a b)
        rw [funEq,←image_image,img,land]
      · intro i m; rw [snoc,fix _ (mem_insert_of_mem m)]; simp [show i≠a from fun e => an (e ▸ m)]
  have exists' (paths : ∀ x,∃ y ∈ S,ReflTransGen E x y) :
      ∃ w,fits w ∧ w.length=Fintype.card Q-S.card ∧ ∀ x ∈ S,run w x=x := by
    obtain ⟨w,ok,img,len,fix⟩ := build _ S rfl paths
    exact ⟨w,⟨ok,img⟩,by simpa [card_sdiff_of_subset (subset_univ S)] using len,fix⟩
  refine ⟨⟨?_,fun p => (exists' p).elim (fun w h => ⟨w,h.1⟩)⟩,?_⟩
  · rintro ⟨w,ok,img⟩ x; exact ⟨_,img ▸ mem_image_of_mem _ (mem_univ x),trace _ ok x⟩
  · intro p; refine ⟨exists' p,?_,?_⟩
    · obtain ⟨w,fit,len,_⟩ := exists' p; exact ⟨w,fit,len⟩
    · rintro k ⟨w,⟨_,eq⟩,rfl⟩; have h := lower w univ; rw [eq,card_univ] at h; omega

end ArrowImage
