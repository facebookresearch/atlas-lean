/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Filter
import Mathlib.Tactic

/-! # Room assignments when course times are already fixed -/

@[expose] public section
namespace RoomCertificate

/-- **Courses present in one fixed time slot.**
Use one distinct index for each course, even when two courses have the same instructor.
Collect precisely the indices whose assigned slot is the slot being queried.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Time tables, p. 235,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Fixed course times
and interchangeable rooms are the setting considered here. -/
def courses {T : Type*} [DecidableEq T] {n : Nat} (slot : Fin n → T) (t : T) : Finset (Fin n) :=
  Finset.univ.filter (fun j => slot j = t)

/-- **Room number of a course in the canonical assignment.**
The number of course indices strictly smaller than `i` that share the slot of `i`; read as a
room number counted from zero. Its properties as a room assignment are stated in `feasible`.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Time tables, p. 235,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. -/
def rank {T : Type*} [DecidableEq T] {n : Nat} (slot : Fin n → T) (i : Fin n) :=
  ((courses slot (slot i)).filter (· < i)).card

private theorem strict {T : Type*} [DecidableEq T] {n : Nat} (s : Fin n → T) {i j : Fin n}
    (lt : i < j) (e : s i = s j) : rank s i < rank s j := by
  dsimp [rank]; rw [e]; apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).2
  · exact ⟨i,by simp [courses,e,lt],by simp⟩
  · intro x hx; obtain ⟨a,b⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨a,b.trans lt⟩

private theorem within {T : Type*} [DecidableEq T] {n : Nat} (s : Fin n → T) (i : Fin n) :
    rank s i < (courses s (s i)).card := by
  apply Finset.card_lt_card; apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
  exact ⟨i,by simp [courses],by simp⟩

/-- **Professor checks and a count per slot characterize feasible room assignments.**
Given fixed slots, instructor assignments, an availability predicate and $r$ interchangeable
rooms, a room assignment exists such that every course's instructor is available at its slot
and any two distinct courses in the same slot have different instructors and different rooms,
exactly when each instructor is available at their course's slot, no two distinct courses in
one slot share an instructor, and each slot has at most $r$ courses. Whenever each slot has at
most $r$ courses, every rank is below $r$ and distinct courses in the same slot get distinct
ranks. Empty courses, unused times and zero rooms need no special convention.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Time tables, p. 235,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text names the
scheduling constraints; the fixed-slot equivalence and rank certificate are proved here,
without claiming a solver for general timetabling. -/
theorem feasible {T P : Type*} [DecidableEq T] {n : Nat} (slot : Fin n → T) (prof : Fin n → P)
    (allowed : P → T → Prop) (r : Nat) :
    ((∃ room : Fin n → Fin r, (∀ i, allowed (prof i) (slot i)) ∧
      ∀ i j, slot i = slot j → i ≠ j → prof i ≠ prof j ∧ room i ≠ room j) ↔
      (∀ i, allowed (prof i) (slot i)) ∧ (∀ i j, slot i = slot j → i ≠ j → prof i ≠ prof j) ∧
      ∀ t, (courses slot t).card ≤ r) ∧
    ((∀ t, (courses slot t).card ≤ r) → (∀ i, rank slot i < r) ∧
      ∀ i j, slot i = slot j → i ≠ j → rank slot i ≠ rank slot j) := by
  have uniq (i j : Fin n) (e : slot i = slot j) (ne : i ≠ j) : rank slot i ≠ rank slot j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact (strict slot h e).ne
    · exact (strict slot h e.symm).ne'
  have small (h : ∀ t, (courses slot t).card ≤ r) (i) := (within slot i).trans_le (h _)
  refine ⟨⟨?_,?_⟩,fun h => ⟨small h,uniq⟩⟩
  · rintro ⟨room,ok,safe⟩; refine ⟨ok,fun i j e ne => (safe i j e ne).1,?_⟩; intro t
    let S := courses slot t
    have inj : Set.InjOn room (S : Set (Fin n)) := by
      intro i hi j hj eq; by_contra ne
      exact (safe i j (by have a : slot i = t := (Finset.mem_filter.mp hi).2
                          have b : slot j = t := (Finset.mem_filter.mp hj).2
                          exact a.trans b.symm) ne).2 eq
    have b := Finset.card_le_univ (S.image room)
    simpa [Finset.card_image_of_injOn inj,S] using b
  · rintro ⟨ok,conf,h⟩; exact ⟨fun i => ⟨_,small h i⟩,ok,fun i j e ne =>
      ⟨conf i j e ne,fun eq => uniq i j e ne (congrArg Fin.val eq)⟩⟩

end RoomCertificate
