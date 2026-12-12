/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Alternating tracks and binary prefix excursions -/

@[expose] public section
namespace AlternatingTracks
open Finset

/-- **A schedule assigns each arriving bit to a track ready for that bit and flips its readiness.**
The set $S$ contains the tracks initially ready for true. Each track therefore sees
an alternating subsequence in original order. A track need not be used.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, ordered subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
subsequences. The track rules are local. Defined here. -/
inductive Serve {n : Nat} : Finset (Fin n) → List Bool → Prop where
  | nil (S) : Serve S []
  | up {S w i} : i ∈ S → Serve (S.erase i) w → Serve S (true::w)
  | down {S w i} : i ∉ S → Serve (insert i S) w → Serve S (false::w)

/-- **The required budgets record the largest positive and negative prefix excursions.**
The first number counts tracks initially ready for true and the second for false.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, ordered subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary words. Defined here. -/
def need : List Bool → Nat × Nat
  | [] => (0,0)
  | true::w => ((need w).1+1,(need w).2-1)
  | false::w => ((need w).1-1,(need w).2+1)

/-- **The prefix height adds one for true and subtracts one for false.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, ordered subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary strings. Defined here. -/
def height (w : List Bool) : Int := (w.map (fun b => if b then (1:Int) else -1)).sum

/-- **The minimum alternating track count is the vertical range of the entire prefix walk.**
With separate budgets $u$ and $d$ for the first direction of each track, feasibility
means all prefix heights lie between $-d$ and $u$. The empty prefix is included. The
highest height and the negative of the lowest height are separately necessary and
jointly sufficient; their sum is the least total number of tracks. Both are zero for
the empty input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, ordered subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
binary subsequences. The track optimum is local. Proved here. -/
theorem rangeLaw (w : List Bool) :
    let u := (need w).1; let d := (need w).2; let H := {z | ∃ p,p <+: w ∧ height p=z}
    IsGreatest H (u:Int) ∧ IsLeast H (-(d:Int)) ∧
      (∀ n (S : Finset (Fin n)),Serve S w ↔ u≤S.card ∧ d≤n-S.card) ∧
      IsLeast {n | ∃ S : Finset (Fin n),Serve S w} (u+d) := by
  intro u d H
  let levels (w : List Bool) : Set Int := {z | ∃ p,p <+: w ∧ height p=z}
  have form (b) (w : List Bool) (z) :
      z ∈ levels (b::w) ↔ z=0 ∨ ∃ h ∈ levels w,z=(if b then 1 else -1)+h := by
    constructor
    · rintro ⟨p,h,rfl⟩; cases p with
      | nil => exact Or.inl rfl
      | cons a p => obtain ⟨t,e⟩ := h; obtain ⟨rfl,eq⟩ := List.cons.inj e
                    exact Or.inr ⟨height p,⟨p,⟨t,eq⟩,rfl⟩,by simp [height]⟩
    · rintro (rfl|⟨h,⟨p,⟨t,e⟩,rfl⟩,rfl⟩); · exact ⟨[],by simp,rfl⟩
      exact ⟨b::p,⟨t,by simp [e]⟩,by simp [height]⟩
  have extrema (w) : IsGreatest (levels w) ((need w).1:Int) ∧
      IsLeast (levels w) (-((need w).2:Int)) := by
    induction w with
    | nil => simp [levels,height,need,IsGreatest,IsLeast,upperBounds,lowerBounds]
    | cons b w ih =>
      obtain ⟨hi,lo⟩ := ih; let v : Int := if b then 1 else -1
      have U : IsGreatest (levels (b::w)) (max 0 (v+(need w).1)) := by
        constructor
        · rcases le_total (v+((need w).1:Int)) 0 with h|h
          · rw [max_eq_left h]; exact (form ..).2 (Or.inl rfl)
          · rw [max_eq_right h]; exact (form ..).2 (Or.inr ⟨_,hi.1,rfl⟩)
        · intro x xm; rcases (form ..).1 xm with rfl|⟨z,zm,rfl⟩
          · exact le_max_left ..
          · exact (add_le_add_right (hi.2 zm) v).trans (le_max_right ..)
      have D : IsLeast (levels (b::w)) (min 0 (v-((need w).2:Int))) := by
        constructor
        · rcases le_total 0 (v-((need w).2:Int)) with h|h
          · rw [min_eq_left h]; exact (form ..).2 (Or.inl rfl)
          · rw [min_eq_right h]; exact (form ..).2 (Or.inr ⟨_,lo.1,by simp [v,sub_eq_add_neg]⟩)
        · intro x xm; rcases (form ..).1 xm with rfl|⟨z,zm,rfl⟩
          · exact min_le_left ..
          · exact (min_le_right ..).trans (by have l := lo.2 zm; dsimp [v]; omega)
      have h1 : ((need (b::w)).1:Int)=max 0 (v+(need w).1) := by cases b <;> simp [need,v] <;> omega
      have h2 : -((need (b::w)).2:Int)=min 0 (v-((need w).2:Int)) := by
        cases b <;> simp [need,v] <;> omega
      rw [h1,h2]; exact ⟨U,D⟩
  have cond (w) {n} (S : Finset (Fin n)) : Serve S w ↔ (need w).1≤S.card ∧ (need w).2≤n-S.card := by
    induction w generalizing S with
    | nil => exact ⟨fun _ => by simp [need],fun _ => .nil S⟩
    | cons b w ih =>
      have cap : S.card≤n := by simpa using card_le_univ S
      cases b with
      | true =>
        constructor
        · intro plan; cases plan with | up m h =>
            have b := (ih _).1 h; rw [card_erase_of_mem m] at b
            simp [need]; have := card_pos.mpr ⟨_,m⟩; omega
        · intro bound; have pos : S.Nonempty := card_pos.mp (by simp [need] at bound; omega)
          obtain ⟨i,m⟩ := pos; apply Serve.up m; apply (ih _).2
          rw [card_erase_of_mem m]; simp [need] at bound; omega
      | false =>
        constructor
        · intro plan; cases plan with | down m h =>
            rename_i i; have bound := card_le_univ (insert i S)
            rw [card_insert_of_notMem m] at bound
            have b := (ih _).1 h; rw [card_insert_of_notMem m] at b
            simp at bound; simp [need]; omega
        · intro bound; have pos : Sᶜ.Nonempty := card_pos.mp (by
            rw [card_compl]; simp [need] at bound; simp; omega)
          obtain ⟨i,m⟩ := pos; have no := mem_compl.mp m; apply Serve.down no; apply (ih _).2
          rw [card_insert_of_notMem no]; simp [need] at bound; omega
  refine ⟨(extrema w).1,(extrema w).2,fun _ => cond _,?_⟩
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (u+d)))) (n:=u) (by simp)
  refine ⟨⟨S,(cond _ _).2 (by change u≤_ ∧ d≤_; omega)⟩,?_⟩
  rintro n ⟨s,h⟩; have cap : s.card≤n := by simpa using card_le_univ s
  have := (cond _ _).1 h; change u≤_ ∧ d≤_ at this; omega

end AlternatingTracks
