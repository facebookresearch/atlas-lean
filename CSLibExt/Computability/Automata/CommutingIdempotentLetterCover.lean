/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Minimum image length for commuting retractions -/

@[expose] public section
namespace RetractCover
open Finset

/-- **The moved set of a letter contains exactly the states it fails to fix.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The moved set is local. Defined here. -/
def moved {Q A : Type*} [Fintype Q] [DecidableEq Q] (d : Q → A → Q) (a : A) :=
  univ.filter (fun q => d q a ≠ q)

/-- **A shortest minimum-image word uses a least cover by letter move sets.**
For finitely many states and letters, with idempotent pairwise commuting steps the reachable image
is the intersection
of the fixed sets of the letters used. Repetitions never improve this image. Thus
an exact length budget reduces to a cover of the states moved by any letter, not a
search through longer ordered runs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite-state transitions. The cover criterion is local. Proved here. -/
theorem shortest {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (d : Q → A → Q) (idem : ∀ q a, d (d q a) a = d q a)
    (comm : ∀ q a b, d (d q a) b = d (d q b) a) :
    let img := fun (w : List A) => univ.image (fun q => w.foldl d q)
    let cover := fun (S : Finset A) => S.biUnion (moved d)
    (∀ w,img w=(cover w.toFinset)ᶜ) ∧ ∀ k,
      (∃ w : List A,w.length ≤ k ∧ ∀ v,(img w).card ≤ (img v).card) ↔
        ∃ S : Finset A,S.card ≤ k ∧ cover S=cover univ := by
  classical
  intro img cover
  have push (w : List A) q a : d (w.foldl d q) a=w.foldl d (d q a) := by
    induction w generalizing q with
    | nil => rfl
    | cons b w ih => simp only [List.foldl_cons,ih,comm q b a]
  have fixed (w : List A) q a (m : a ∈ w) : d (w.foldl d q) a=w.foldl d q := by
    induction w generalizing q with
    | nil => simp at m
    | cons b w ih => rcases List.mem_cons.mp m with rfl|mem
                     · simp only [List.foldl_cons,push,idem]
                     · exact ih _ mem
  have keep (w : List A) q (ok : ∀ a ∈ w,d q a=q) : w.foldl d q=q := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [List.foldl_cons,ok _ (by simp)]; exact ih (fun b m => ok b (by simp [m]))
  have form w : img w=(cover w.toFinset)ᶜ := by
    ext q; simp only [img,cover,mem_image,mem_univ,true_and,mem_compl,mem_biUnion,moved,
      mem_filter,List.mem_toFinset,not_exists,not_and,not_not]; constructor
    · rintro ⟨x,rfl⟩; exact fixed w x
    · intro ok; exact ⟨q,keep w q ok⟩
  have inc S : cover S ⊆ cover univ := by
    intro q h; obtain ⟨a,_,m⟩ := mem_biUnion.mp h; exact mem_biUnion.mpr ⟨a,mem_univ _,m⟩
  have back (S : Finset A) : S.toList.toFinset=S := by simp
  refine ⟨form,?_⟩; intro k; constructor
  · rintro ⟨w,le,opt⟩; refine ⟨w.toFinset,w.toFinset_card_le.trans le,?_⟩
    have h := opt (univ : Finset A).toList; rw [form,form,back] at h
    exact compl_injective (eq_of_subset_of_card_le (compl_subset_compl.mpr (inc _)) h).symm
  · rintro ⟨S,le,eq⟩; refine ⟨S.toList,by simpa using le,?_⟩; intro v
    rw [form,form,back,eq]; exact card_le_card (compl_subset_compl.mpr (inc _))

end RetractCover
