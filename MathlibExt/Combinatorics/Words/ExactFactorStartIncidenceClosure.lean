/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Exact factor starts in a partially forced text -/

@[expose] public section
namespace FactorStarts
open Finset

/-- **A named start matches if every offset of the pattern agrees with the host cell.**
The caller restricts starts to those for which the full window fits in the finite row.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
indexed symbols and substrings. The matching predicate is local. Defined here. -/
def Match {A : Type*} {m : Nat} (p : Fin m → A) (t : Nat → A) (i : Nat) :=
  ∀ j,t (i+j.val)=p j

/-- **Overlap consistency and closure under forced matches characterize exact occurrence sets.**
Fix a nonempty pattern, a finite host length, and desired starts that fit. A pattern-
free spare letter is available. At a claimed cell, every covering offset must agree.
If for every offset of another window some claim already forces its required letter,
that window must be among the claims. No assumptions on borders or spacing are needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
word indices. The independent-pattern completion criterion is local. Proved here. -/
theorem realize {A : Type*} {m n : Nat} (p : Fin m → A)
    (blank : A) (spare : ∀ i, p i ≠ blank) (S : Finset Nat) (fit : ∀ i ∈ S, i + m ≤ n) :
    let needs := fun x a => ∃ i ∈ S,∃ j : Fin m,x=i+j.val ∧ p j=a
    let consistent := ∀ x a b,needs x a → needs x b → a=b
    let forced := fun i => i+m≤n ∧ ∀ j : Fin m,needs (i+j.val) (p j)
    (∃ t : Nat → A,(∀ i,i ∈ S ↔ i+m≤n ∧ Match p t i) ∧ ∀ x,¬(∃ a,needs x a) → t x=blank) ↔
      consistent ∧ ∀ i,forced i → i ∈ S := by
  classical
  intro needs consistent forced
  constructor
  · rintro ⟨t,obs,_⟩; have must {x a} (h : needs x a) : t x=a := by
      obtain ⟨i,im,j,rfl,rfl⟩ := h; exact ((obs i).1 im).2 j
    exact ⟨fun _ _ _ a b => (must a).symm.trans (must b),
      fun i h => (obs i).2 ⟨h.1,fun j => must (h.2 j)⟩⟩
  · rintro ⟨agree,closed⟩; let t := fun x => if h : ∃ a,needs x a then h.choose else blank
    have holds {x a} (h : needs x a) : t x=a := by
      have ex : ∃ b,needs x b := ⟨_,h⟩; exact (dite_eq_left ex).trans (agree _ _ _ ex.choose_spec h)
    refine ⟨t,?_,fun x no => dite_eq_right no⟩; intro i; constructor
    · intro im; exact ⟨fit i im,fun j => holds ⟨i,im,j,rfl,rfl⟩⟩
    · rintro ⟨inside,mt⟩; apply closed; refine ⟨inside,?_⟩; intro j
      have h := mt j; by_cases ex : ∃ a,needs (i+j.val) a
      · exact (holds ex.choose_spec ▸ h) ▸ ex.choose_spec
      · rw [show t (i+j.val)=blank from dite_eq_right ex] at h; exact (spare j h.symm).elim

end FactorStarts
