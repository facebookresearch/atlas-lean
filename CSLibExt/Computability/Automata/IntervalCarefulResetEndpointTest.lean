/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Safe synchronization with interval domains and ordered transitions -/

@[expose] public section
namespace CarefulEnds
open Finset

/-- **A word is safe at a state when each letter is enabled when read.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
state runs. The partial-letter safety condition is local. Defined here. -/
def Safe {Q A : Type*} (d : Q → A → Q) (on : Q → A → Prop) : List A → Q → Prop
  | [],_ => True | a::w,x => on x a ∧ Safe d on w (d x a)

private def ends {Q A : Type*} [LinearOrder Q] (d : Q → A → Q) (p : Q × Q) (a : A) :=
  (min (d p.1 a) (d p.2 a),max (d p.1 a) (d p.2 a))

private def pass {Q A : Type*} [LinearOrder Q] (d : Q → A → Q) (on : Q → A → Prop) :
    List A → Q × Q → Prop
  | [],p => p.1=p.2 | a::w,p => on p.1 a ∧ on p.2 a ∧ pass d on w (ends d p a)

/-- **Two endpoint trajectories decide careful reset, with a finite strict-pair search horizon.**
On a finite chain each letter has a convex enabled domain and sends an intermediate
enabled point between the two enabled endpoint images. This includes monotone and
order-reversing letters. A word safely merges an entire nonempty interval precisely
when its two endpoints can both read it and end together. If any reset word exists,
one is no longer than the total number of strictly ordered endpoint pairs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic runs. The partial-domain reduction and horizon are local. Proved here. -/
theorem reset {Q A : Type*} [Fintype Q] [LinearOrder Q] (d : Q → A → Q) (on : Q → A → Prop)
    (interval : ∀ a l x h, l ≤ x → x ≤ h → on l a → on h a → on x a ∧
      min (d l a) (d h a) ≤ d x a ∧ d x a ≤ max (d l a) (d h a)) (l h : Q) (lh : l ≤ h) :
    let test := fun (w : List A) => ∃ y,∀ x,l≤x → x≤h → Safe d on w x ∧ w.foldl d x=y
    let N := (univ.filter (fun p : Q × Q => p.1<p.2)).card
    (∀ w,test w ↔ Safe d on w l ∧ Safe d on w h ∧ w.foldl d l=w.foldl d h) ∧
      ((∃ w,test w) ↔ ∃ w,w.length≤N ∧ test w) := by
  classical
  intro test N
  have pair w (p : Q × Q) : pass d on w p ↔ Safe d on w p.1 ∧ Safe d on w p.2 ∧
      w.foldl d p.1=w.foldl d p.2 := by
    induction w generalizing p with
    | nil => simp [pass,Safe]
    | cons a w ih =>
      simp only [pass,ih,Safe,List.foldl_cons,ends]
      rcases le_total (d p.1 a) (d p.2 a) with e|e <;>
        simp [e] <;> tauto
  have sweep w (p : Q × Q) (good : pass d on w p) :
      ∃ y,∀ x,p.1≤x → x≤p.2 → Safe d on w x ∧ w.foldl d x=y := by
    induction w generalizing p with
    | nil =>
      have e : p.1=p.2 := good
      exact ⟨p.1,fun x le hi => ⟨trivial,le_antisymm (hi.trans e.ge) le⟩⟩
    | cons a w ih =>
      obtain ⟨onl,onh,next⟩ := good; obtain ⟨y,ok⟩ := ih _ next; refine ⟨y,?_⟩
      intro x lx xh; obtain ⟨enabled,lo,hi⟩ := interval a _ _ _ lx xh onl onh
      obtain ⟨tail,eq⟩ := ok (d x a) lo hi; exact ⟨⟨enabled,tail⟩,eq⟩
  have check w : test w ↔ pass d on w (l,h) := by
    constructor
    · rintro ⟨y,ok⟩; obtain ⟨a,e⟩ := ok l le_rfl lh; obtain ⟨b,v⟩ := ok h lh le_rfl
      exact (pair ..).2 ⟨a,b,e.trans v.symm⟩
    · exact sweep w (l,h)
  let T := univ.filter (fun p : Q × Q => p.1<p.2)
  let B := fun k => T.filter (fun p => ∃ w : List A,w.length≤k ∧ pass d on w p)
  have mono k : B k ⊆ B (k+1) := by
    intro p m; obtain ⟨pm,w,le,ok⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨pm,w,by omega,ok⟩
  have plateau : ∃ k,k≤N ∧ B k=B (k+1) := by
    by_contra! no
    have inc k (le : k≤N) := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono k,no k le⟩)
    have lower k (m : k≤N+1) : k≤(B k).card := by
      induction k with
      | zero => omega
      | succ k ih => have := inc k (by omega); have := ih (by omega); omega
    have u := card_le_card (show B (N+1) ⊆ T from filter_subset ..); have v := lower (N+1) le_rfl
    change _≤N at u; omega
  obtain ⟨k,kn,eq⟩ := plateau
  have short w (p : Q × Q) (ord : p.1≤p.2) (ok : pass d on w p) :
      ∃ u : List A,u.length≤k ∧ pass d on u p := by
    induction w generalizing p with
    | nil => exact ⟨[],by simp,ok⟩
    | cons a w ih =>
      by_cases same : p.1=p.2; · exact ⟨[],by simp,same⟩
      obtain ⟨u,le,tail⟩ := ih (ends d p a) (min_le_max ..) ok.2.2
      have mem : p ∈ B (k+1) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne ord same⟩,
        a::u,by simp; omega,ok.1,ok.2.1,tail⟩
      rw [←eq] at mem; exact (mem_filter.mp mem).2
  refine ⟨fun w => (check w).trans (pair ..),?_⟩; constructor
  · rintro ⟨w,m⟩; obtain ⟨u,n,ok⟩ := short w (l,h) lh ((check _).1 m)
    exact ⟨u,n.trans kn,(check _).2 ok⟩
  · rintro ⟨w,_,ok⟩; exact ⟨w,ok⟩

end CarefulEnds
