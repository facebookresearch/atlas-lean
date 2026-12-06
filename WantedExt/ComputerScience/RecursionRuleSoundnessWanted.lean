/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Insert

/-!
# Soundness of Hoare logic with a recursive procedure

The language and partial-correctness calculus follow T. Nipkow,
"Hoare logics for recursive procedures and unbounded nondeterminism",
CSL 2002, LNCS 2471, Sections 2–3.
-/

public section

namespace Cslib.RecursiveHoare

universe u v

/-- Commands with arbitrary nondeterministic actions and one parameterless procedure. -/
inductive Cmd (State : Type u) where
  | action (successors : State → Set State)
  | seq (first second : Cmd State)
  | ite (guard : State → Prop) (thenBranch elseBranch : Cmd State)
  | while (guard : State → Prop) (loopBody : Cmd State)
  | call

/-- Ordinary terminating big-step executions, with the fixed procedure body `body`. -/
inductive Exec {State : Type u} (body : Cmd State) : Cmd State → State → State → Prop
  | action {f : State → Set State} {s t : State} (h : t ∈ f s) :
      Exec body (.action f) s t
  | seq {c₁ c₂ : Cmd State} {s t r : State}
      (h₁ : Exec body c₁ s t) (h₂ : Exec body c₂ t r) :
      Exec body (.seq c₁ c₂) s r
  | iteTrue {b : State → Prop} {c₁ c₂ : Cmd State} {s t : State}
      (hb : b s) (h : Exec body c₁ s t) : Exec body (.ite b c₁ c₂) s t
  | iteFalse {b : State → Prop} {c₁ c₂ : Cmd State} {s t : State}
      (hb : ¬ b s) (h : Exec body c₂ s t) : Exec body (.ite b c₁ c₂) s t
  | whileFalse {b : State → Prop} {c : Cmd State} {s : State}
      (hb : ¬ b s) : Exec body (.while b c) s s
  | whileTrue {b : State → Prop} {c : Cmd State} {s t r : State}
      (hb : b s) (h₁ : Exec body c s t) (h₂ : Exec body (.while b c) t r) :
      Exec body (.while b c) s r
  | call {s t : State} (h : Exec body body s t) : Exec body .call s t

/-- Executions indexed by procedure-call nesting depth; loop iterations preserve the index. -/
inductive ExecAt {State : Type u} (body : Cmd State) :
    Nat → Cmd State → State → State → Prop
  | action {n : Nat} {f : State → Set State} {s t : State} (h : t ∈ f s) :
      ExecAt body n (.action f) s t
  | seq {n : Nat} {c₁ c₂ : Cmd State} {s t r : State}
      (h₁ : ExecAt body n c₁ s t) (h₂ : ExecAt body n c₂ t r) :
      ExecAt body n (.seq c₁ c₂) s r
  | iteTrue {n : Nat} {b : State → Prop} {c₁ c₂ : Cmd State} {s t : State}
      (hb : b s) (h : ExecAt body n c₁ s t) : ExecAt body n (.ite b c₁ c₂) s t
  | iteFalse {n : Nat} {b : State → Prop} {c₁ c₂ : Cmd State} {s t : State}
      (hb : ¬ b s) (h : ExecAt body n c₂ s t) : ExecAt body n (.ite b c₁ c₂) s t
  | whileFalse {n : Nat} {b : State → Prop} {c : Cmd State} {s : State}
      (hb : ¬ b s) : ExecAt body n (.while b c) s s
  | whileTrue {n : Nat} {b : State → Prop} {c : Cmd State} {s t r : State}
      (hb : b s) (h₁ : ExecAt body n c s t) (h₂ : ExecAt body n (.while b c) t r) :
      ExecAt body n (.while b c) s r
  | call {n : Nat} {s t : State} (h : ExecAt body n body s t) :
      ExecAt body (n + 1) .call s t

/-- Assertions may relate an auxiliary value to the program state. -/
abbrev Assertion (Aux : Type v) (State : Type u) := Aux → State → Prop

/-- A Hoare triple consists of a precondition, a command, and a postcondition. -/
structure Triple (Aux : Type v) (State : Type u) where
  pre : Assertion Aux State
  command : Cmd State
  post : Assertion Aux State

/-- Partial correctness quantifies over all auxiliary values and terminating executions. -/
def Valid {Aux : Type v} {State : Type u} (body : Cmd State)
    (triple : Triple Aux State) : Prop :=
  ∀ (z : Aux) (s t : State), triple.pre z s → Exec body triple.command s t → triple.post z t

/-- Partial correctness restricted to executions at depth `n`. -/
def ValidAt {Aux : Type v} {State : Type u} (body : Cmd State)
    (n : Nat) (triple : Triple Aux State) : Prop :=
  ∀ (z : Aux) (s t : State),
    triple.pre z s → ExecAt body n triple.command s t → triple.post z t

/-- Contextual validity assumes ordinary validity of every triple in the context. -/
def ContextValid {Aux : Type v} {State : Type u} (body : Cmd State)
    (context : Set (Triple Aux State)) (triple : Triple Aux State) : Prop :=
  (∀ assumed ∈ context, Valid body assumed) → Valid body triple

/-- Both contextual assumptions and the conclusion are interpreted at the same depth. -/
def ContextValidAt {Aux : Type v} {State : Type u} (body : Cmd State)
    (n : Nat) (context : Set (Triple Aux State)) (triple : Triple Aux State) : Prop :=
  (∀ assumed ∈ context, ValidAt body n assumed) → ValidAt body n triple

/-- The syntactic partial-correctness calculus, including singleton call assumptions and recursion.
The consequence rule uses Nipkow's implication between universally quantified auxiliary
assertions at each pair of initial and final states. -/
inductive Derivable {Aux : Type v} {State : Type u} (body : Cmd State) :
    Set (Triple Aux State) → Triple Aux State → Prop
  | action (C : Set (Triple Aux State)) (f : State → Set State) (Q : Assertion Aux State) :
      Derivable body C ⟨fun z s => ∀ t ∈ f s, Q z t, .action f, Q⟩
  | seq {C : Set (Triple Aux State)} {P R Q : Assertion Aux State} {c₁ c₂ : Cmd State}
      (h₁ : Derivable body C ⟨P, c₁, R⟩) (h₂ : Derivable body C ⟨R, c₂, Q⟩) :
      Derivable body C ⟨P, .seq c₁ c₂, Q⟩
  | ite {C : Set (Triple Aux State)} {P Q : Assertion Aux State}
      {b : State → Prop} {c₁ c₂ : Cmd State}
      (h₁ : Derivable body C ⟨fun z s => P z s ∧ b s, c₁, Q⟩)
      (h₂ : Derivable body C ⟨fun z s => P z s ∧ ¬ b s, c₂, Q⟩) :
      Derivable body C ⟨P, .ite b c₁ c₂, Q⟩
  | while {C : Set (Triple Aux State)} {P : Assertion Aux State}
      {b : State → Prop} {c : Cmd State}
      (h : Derivable body C ⟨fun z s => P z s ∧ b s, c, P⟩) :
      Derivable body C ⟨P, .while b c, fun z s => P z s ∧ ¬ b s⟩
  | consequence {C : Set (Triple Aux State)} {P P' Q Q' : Assertion Aux State}
      {c : Cmd State} (h : Derivable body C ⟨P', c, Q'⟩)
      (hcon : ∀ s t : State,
        (∀ z : Aux, P' z s → Q' z t) → (∀ z : Aux, P z s → Q z t)) :
      Derivable body C ⟨P, c, Q⟩
  | assumption {P Q : Assertion Aux State} :
      Derivable body {⟨P, .call, Q⟩} ⟨P, .call, Q⟩
  | recursion {P Q : Assertion Aux State}
      (h : Derivable body {⟨P, .call, Q⟩} ⟨P, body, Q⟩) :
      Derivable body ∅ ⟨P, .call, Q⟩

/-- **Soundness of the recursion rule and the Hoare calculus.** Every derivable contextual
judgement is contextually valid at every procedure-call depth and is consequently contextually
valid for ordinary terminating execution. No bound is imposed on nondeterministic successor
sets or loop iterations, and no termination assertion is made.

The source proves depth-indexed soundness by induction on the derivation; the recursion case
uses induction on depth, with depth zero vacuous for calls.

T. Nipkow, "Hoare logics for recursive procedures and unbounded nondeterminism",
CSL 2002, LNCS 2471, Sections 2–3, especially the soundness theorem in Section 3,
https://www21.in.tum.de/~nipkow/pubs/csl02.pdf.
See also K. R. Apt, F. S. de Boer and E.-R. Olderog,
*Verification of Sequential and Concurrent Programs*, third edition, Springer, 2009. -/
theorem_wanted derivable_contextualSoundness {Aux : Type v} {State : Type u}
    (body : Cmd State) (C : Set (Triple Aux State)) (P Q : Assertion Aux State)
    (c : Cmd State) (h : Derivable body C ⟨P, c, Q⟩) :
    (∀ n : Nat, ContextValidAt body n C ⟨P, c, Q⟩) ∧ ContextValid body C ⟨P, c, Q⟩

end Cslib.RecursiveHoare
