/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Finite feedback horizons for controlling a Mealy machine -/

@[expose] public section
namespace MealyPlan
open Finset

/-- **A bounded policy either stops or chooses an input and continues according to the output.**
The natural index is an upper bound on the number of inputs. Different output branches
may stop at different times. A policy does not see the hidden state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
describes Mealy input and output. Defined here. -/
inductive Policy (A B : Type*) : Nat → Type _ where
  | stop {n} : Policy A B n
  | ask {n} (a : A) (next : B → Policy A B n) : Policy A B (n+1)

/-- **The policy's terminal state is determined once its actual initial state is fixed.**
A stop leaves the actual state unchanged.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
Mealy transitions. Defined here. -/
def finish {A B Q : Type*} (δ : Q → A → Q) (out : Q → A → B) : {n : Nat} → Policy A B n → Q → Q
  | _,.stop,q => q | _,.ask a next,q => finish δ out (next (out q a)) (δ q a)

/-- **The next belief consists of all successors compatible with the observed output.**
An impossible observation gives an empty set of candidate states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the state and output maps. Defined here. -/
def after {A B Q : Type*} [DecidableEq Q] [DecidableEq B] (δ : Q → A → Q) (out : Q → A → B)
    (S : Finset Q) (a : A) (b : B) := (S.filter (fun q => out q a=b)).image (fun q => δ q a)

/-- **The winning beliefs at a depth bound permit immediate success or one successful first input.**
Immediate success requires every possible state to be in the target. For a first input
to work, each output-conditioned belief must be winning at the smaller bound.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the Mealy model. Defined here. -/
def winning {A B Q : Type*} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq Q] [DecidableEq B]
    (δ : Q → A → Q) (out : Q → A → B) (T : Finset Q) : Nat → Finset (Finset Q)
  | 0 => univ.filter (fun S => S ⊆ T)
  | n+1 => univ.filter (fun S => S ⊆ T ∨ ∃ a,∀ b,after δ out S a b ∈ winning δ out T n)

/-- **Winning beliefs characterize feedback target forcing, with a finite cutoff.**
The target concerns the actual final state for every possible start. For finite state,
input and output types, any belief admitting some finite bounded policy already admits
one by the number of subsets of the state set. Winning sets are constant from that bound
onward. This is not a requirement that all input sequences achieve the target.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
Mealy observations. Proved here. -/
theorem solve {A B Q : Type*} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq Q] [DecidableEq B]
    (δ : Q → A → Q) (out : Q → A → B) (T : Finset Q) :
    let W := winning δ out T
    let N := 2^Fintype.card Q
    (∀ n S,S ∈ W n ↔ ∃ p : Policy A B n, ∀ q ∈ S,finish δ out p q ∈ T) ∧
    (∀ k,W (N+k)=W N) ∧ (∀ S,(∃ n,S ∈ W n) ↔ S ∈ W N) := by
  classical
  intro W N
  have spec (n : Nat) (S : Finset Q) : S ∈ W n ↔
      ∃ p : Policy A B n,∀ q ∈ S,finish δ out p q ∈ T := by
    induction n generalizing S with
    | zero => simp only [W,winning,mem_filter,mem_univ,true_and]; constructor
              · intro h; exact ⟨.stop,h⟩
              · rintro ⟨p,h⟩; cases p; exact h
    | succ n ih =>
      simp only [W,winning,mem_filter,mem_univ,true_and]; constructor
      · rintro (h|⟨a,h⟩)
        · exact ⟨.stop,h⟩
        · choose pol ok using fun b => (ih _).1 (h b); refine ⟨.ask a pol,?_⟩
          intro q m; exact ok (out q a) _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨m,rfl⟩,rfl⟩)
      · rintro ⟨p,h⟩; cases p with
        | stop => exact Or.inl h
        | ask a next =>
          right; refine ⟨a,fun b => (ih _).2 ⟨next b,?_⟩⟩
          intro u m; obtain ⟨q,c,rfl⟩ := mem_image.mp m; obtain ⟨qs,e⟩ := mem_filter.mp c
          simpa only [finish,e] using h q qs
  have up (n : Nat) : W n ⊆ W (n+1) := by
    induction n with
    | zero => intro S h; exact mem_filter.mpr ⟨mem_univ _,Or.inl ((mem_filter.mp h).2)⟩
    | succ n ih => intro S h; rcases (mem_filter.mp h).2 with done|⟨a,p⟩
                   · exact mem_filter.mpr ⟨mem_univ _,Or.inl done⟩
                   · exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨a,fun b => ih (p b)⟩⟩
  have stable (n : Nat) (eq : W (n+1)=W n) (k : Nat) : W (n+k)=W n := by
    induction k with
    | zero => rfl
    | succ k ih => calc W (n+k+1) = W (n+1) := by
                           ext S; simp only [W,winning,mem_filter,mem_univ,true_and] at ih ⊢
                           rw [ih]
                       _ = W n := eq
  have fixed (k : Nat) : W (N+k)=W N := by
    by_cases stop : ∃ j≤N,W (j+1)=W j
    · obtain ⟨j,le,e⟩ := stop; have l := stable j e (N-j+k); have r := stable j e (N-j)
      simpa only [show j+(N-j+k)=N+k by omega,show j+(N-j)=N by omega] using l.trans r.symm
    · have grow (j : Nat) (le : j≤N+1) : j≤(W j).card := by
        induction j with
        | zero => omega
        | succ j ih => have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨up j,by grind⟩)
                       have := ih (by omega); omega
      have too := grow (N+1) le_rfl; have cap := (W (N+1)).card_le_univ
      simp [N] at cap too; omega
  refine ⟨spec,fixed,fun S => ⟨?_,fun h => ⟨_,h⟩⟩⟩; rintro ⟨j,h⟩
  have later (k : Nat) : S ∈ W (j+k) := by
    induction k with | zero => exact h | succ k ih => exact up _ ih
  have m := later N; rw [Nat.add_comm,fixed] at m; exact m

end MealyPlan
