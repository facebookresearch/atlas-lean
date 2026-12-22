/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Factor-closed choices of final states -/

@[expose] public section
namespace FactorFinals
open Relation

/-- **A peel implication removes one exterior letter while keeping the remaining run.**
Right deletion follows an incoming transition from a reachable state. Left deletion
compares runs from the start and its one-letter successor on the same remaining word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic word transitions. The implication graph is local. Defined here. -/
inductive Peel {A Q : Type*} (M : DFA A Q) : Q → Q → Prop where
  | last (w : List A) (a : A) : Peel M (M.step (M.eval w) a) (M.eval w)
  | first (a : A) (w : List A) : Peel M (M.evalFrom (M.step M.start a) w) (M.eval w)

/-- **A final table is factorial when every contiguous factor of every accepted word is accepted.**
The empty factor is included. No separate requirement forces a language to be nonempty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
acceptance by a final table. The closure requirement is local. Defined here. -/
def Closed {A Q : Type*} (M : DFA A Q) (F : Set Q) :=
  ∀ u v w : List A,M.eval (u++v++w) ∈ F → M.eval v ∈ F

/-- **Reachable peel implications describe all completions, with a least and a greatest final set.**
Propagate required final states along implication paths and exclude every state with a
path to a forbidden state. A completion exists exactly when no required state reaches
a forbidden state. The two propagated sets give the extremal completions. Membership
between these bounds alone does not suffice: a chosen table must preserve implications.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies DFA runs. The completion criterion is local. Proved here. -/
theorem complete {A Q : Type*} (M : DFA A Q) (yes no : Set Q) :
    let R := ReflTransGen (Peel M); let low := {q | ∃ p ∈ yes,R p q}
    let high := {p | ∀ q ∈ no,¬R p q}; let ok := fun F => Closed M F ∧ yes ⊆ F ∧ Disjoint F no
    (∀ F,Closed M F ↔ ∀ p q,Peel M p q → p ∈ F → q ∈ F) ∧
      ((∃ F,ok F) ↔ ∀ p ∈ yes,∀ q ∈ no,¬R p q) ∧
      ((∃ F,ok F) → IsLeast {F | ok F} low ∧ IsGreatest {F | ok F} high) := by
  intro R low high ok
  have cat (x) (u v : List A) : M.evalFrom x (u++v)=M.evalFrom (M.evalFrom x u) v := by
    induction u generalizing x with | nil => rfl | cons a u ih => exact ih _
  have table (F : Set Q) : Closed M F ↔ ∀ p q,Peel M p q → p ∈ F → q ∈ F := by
    constructor
    · intro c p q e h; cases e with
      | last w a => apply c [] w [a]; simpa [DFA.eval,cat] using h
      | first a w => apply c [a] w []; simpa [DFA.eval] using h
    · intro h u v w accepted
      have right (s t : List A) : M.eval (s++t) ∈ F → M.eval s ∈ F := by
        induction t using List.reverseRecOn with
        | nil => simp
        | append_singleton t a ih =>
          intro m; apply ih; apply h _ _ (.last (s++t) a)
          simpa only [←List.append_assoc,DFA.eval,cat,DFA.evalFrom_cons,DFA.evalFrom_nil] using m
      have left (s t : List A) : M.eval (s++t) ∈ F → M.eval t ∈ F := by
        induction s with
        | nil => simp
        | cons a s ih => exact fun m => ih (h _ _ (.first a (s++t)) m)
      exact left u v (right (u++v) w accepted)
  have flow {F : Set Q} (h : Closed M F) {p q} (r : R p q) (m : p ∈ F) : q ∈ F := by
    induction r with | refl => exact m | tail _ e ih => exact (table F).1 h _ _ e ih
  have valid {F : Set Q} (h : ok F) (p) (pm : p ∈ yes) (q) (qm : q ∈ no) (r : R p q) : False :=
    Set.disjoint_left.mp h.2.2 (flow h.1 r (h.2.1 pm)) qm
  have bounds' (safe : ∀ p ∈ yes,∀ q ∈ no,¬R p q) : ok low ∧ ok high := by
    constructor
    · refine ⟨(table _).2 ?_,fun p pm => ⟨p,pm,.refl⟩,Set.disjoint_left.mpr ?_⟩
      · rintro p q e ⟨i,m,r⟩; exact ⟨i,m,r.tail e⟩
      · rintro q ⟨p,pm,r⟩ qm; exact safe p pm q qm r
    · refine ⟨(table _).2 ?_,safe,Set.disjoint_left.mpr ?_⟩
      · intro p q e a t tm r; exact a t tm (.head e r)
      · intro p m pm; exact m p pm .refl
  refine ⟨table,⟨fun ⟨_,h⟩ => valid h,fun s => ⟨low,(bounds' s).1⟩⟩,?_⟩
  rintro ⟨F,h⟩; obtain ⟨l,r⟩ := bounds' (valid h)
  refine ⟨⟨l,?_⟩,⟨r,?_⟩⟩
  · rintro T hm q ⟨p,pm,reach⟩; exact flow hm.1 reach (hm.2.1 pm)
  · intro T hm q qm z zm reach; exact Set.disjoint_left.mp hm.2.2 (flow hm.1 reach qm) zm

end FactorFinals
