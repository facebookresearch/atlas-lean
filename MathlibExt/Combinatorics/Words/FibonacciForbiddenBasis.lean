/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # The forbidden-factor antichain of the finite Fibonacci words -/

@[expose] public section
namespace ForbiddenBasis

/-- **The pair of consecutive finite Fibonacci words in old-then-new order.**
The initial singleton words are zero and one. Advance by appending the newer word to the
older one. Factors are taken from every finite block, rather than from an arbitrary
concatenation of separately generated blocks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 26(g), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This gives the word
sequence in the exercise, with indices starting at zero. -/
def blocks : Nat → List Bool × List Bool
  | 0 => ([false],[true]) | n+1 => let (u,v) := blocks n; (v,u++v)

/-- **A word occurs when it appears contiguously within one of the finite Fibonacci blocks.**
The empty word occurs. Any contiguous factor of an occurring word occurs by transitivity,
including its suffix after deleting the first letter or its prefix after deleting the last.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 26(g), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
language whose forbidden factors the exercise seeks. -/
def occurs (w : List Bool) : Prop := ∃ n, w <:+: (blocks n).1

/-- **Select an absent word by testing just its two one-letter end deletions.**
The original word must be absent and both shortened words must occur. These are tests in
the full Fibonacci factor language, not in a bounded sample of the blocks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 26(g), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This defines the
candidate forbidden set by its two immediate boundary tests. -/
def forbidden (w : List Bool) : Prop := ¬occurs w ∧ occurs w.tail ∧ occurs w.dropLast

private theorem closed {x y : List Bool} (h : x <:+: y) (o : occurs y) : occurs x := by
  obtain ⟨n,e⟩ := o; exact ⟨n,h.trans e⟩

private theorem minimal {w : List Bool} (h : forbidden w) {x} (ix : x <:+: w)
    (ne : x ≠ w) : occurs x := by
  obtain ⟨p,s,rfl⟩ := ix
  cases p with
  | cons a p => exact closed (show x <:+: (((a::p)++x++s).tail) from ⟨p,s,rfl⟩) h.2.1
  | nil =>
    cases s using List.reverseRecOn with
    | nil => simp at ne
    | append_singleton u a =>
      apply closed _ h.2.2
      simpa [←List.append_assoc] using (show x <:+: x++u from ⟨[],u,rfl⟩)

/-- **Endpoint-minimal absent words are the unique forbidden antichain for this language.**
Every absent binary word contains a selected word, while no occurring word can contain one.
Two selected words related by contiguous containment must be identical. Conversely any
other forbidden set that defines exactly the same avoidance language and is an antichain
has exactly the same members. This characterizes the whole set without claiming a formula
for the lengths of its elements or an efficient algorithm for testing block occurrence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 26(g), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Part (g) asks for a
forbidden antichain with this avoidance property. The one-letter endpoint test and its
uniqueness follow here from factor closure. -/
theorem canonical :
    (∀ w, ¬occurs w ↔ ∃ f, forbidden f ∧ f <:+: w) ∧
    (∀ u v, forbidden u → forbidden v → u <:+: v → u=v) ∧
    ∀ F : List Bool → Prop,
      (∀ w, ¬occurs w ↔ ∃ f, F f ∧ f <:+: w) →
      (∀ u v, F u → F v → u <:+: v → u=v) → ∀ w, F w ↔ forbidden w := by
  classical
  have allAbsent (w : List Bool) : ¬occurs w ↔ ∃ f, forbidden f ∧ f <:+: w := by
    constructor
    · intro h
      have ex : ∃ n, ∃ x : List Bool, x.length=n ∧ ¬occurs x ∧ x <:+: w :=
        ⟨_,w,rfl,h,List.infix_refl _⟩
      obtain ⟨x,l,absent,ix⟩ := Nat.find_spec ex
      have less {y : List Bool} (iy : y <:+: x) (lt : y.length<x.length) : occurs y := by
        by_contra a; have t := Nat.find_min' ex ⟨y,rfl,a,iy.trans ix⟩; omega
      have ne : x ≠ [] := by rintro rfl; exact absent ⟨0,by simp⟩
      refine ⟨x,⟨absent,less (List.tail_suffix x).isInfix ?_,
        less (List.dropLast_prefix x).isInfix ?_⟩,ix⟩
      all_goals have pos := List.length_pos_iff.mpr ne; simp; omega
    · rintro ⟨f,h,iw⟩ o; exact h.1 (closed iw o)
  have anti (u v : List Bool) (hu : forbidden u) (hv : forbidden v) (iv : u <:+: v) : u=v := by
    by_contra ne; exact hu.1 (minimal hv iv ne)
  refine ⟨allAbsent,anti,?_⟩; intro F exactF antiF w
  have fAbs {x} (hx : F x) : ¬occurs x := (exactF _).2 ⟨x,hx,List.infix_refl _⟩
  constructor
  · intro hw; obtain ⟨v,hv,iv⟩ := (allAbsent w).1 (fAbs hw)
    obtain ⟨u,hu,iu⟩ := (exactF v).1 hv.1
    have e := antiF u w hu hw (iu.trans iv); subst u
    exact List.infix_antisymm iv iu ▸ hv
  · intro hw; obtain ⟨v,hv,iv⟩ := (exactF w).1 hw.1
    by_cases e : v=w
    · exact e ▸ hv
    · exact (fAbs hv (minimal hw iv e)).elim

end ForbiddenBasis
