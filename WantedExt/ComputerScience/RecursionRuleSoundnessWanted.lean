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

/-- Commands with one parameterless procedure: atomic nondeterministic actions `action f` (with `f`
giving the set of successor states of each state), sequential composition `seq c₁ c₂`, conditionals
`ite b c₁ c₂`, loops `while b c`, and the procedure call `call`. -/
inductive Cmd (State : Type u) where
  | action (successors : State → Set State)
  | seq (first second : Cmd State)
  | ite (guard : State → Prop) (thenBranch elseBranch : Cmd State)
  | while (guard : State → Prop) (loopBody : Cmd State)
  | call

/-- Terminating big-step executions `Exec body c s t` (running `c` from `s` can terminate in `t`),
with procedure body `body`: `action f` steps from `s` to any `t ∈ f s`; `seq c₁ c₂` runs `c₁` then
`c₂`; `ite b c₁ c₂` runs `c₁` when `b s` and `c₂` when `¬ b s`; `while b c` stops at once when
`¬ b s` and otherwise runs `c` and then the loop again; `call` runs `body`. -/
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

/-- Executions `ExecAt body n c s t` with a call-depth index `n`: the rules of `Exec` with `n`
unchanged in every rule, loop iterations included, except that `call` at index `n + 1` runs `body`
at index `n`. -/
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

/-- An assertion is a predicate of an auxiliary value and a program state: it assigns a proposition
to each auxiliary value `z` and state `s`. -/
abbrev Assertion (Aux : Type v) (State : Type u) := Aux → State → Prop

/-- A Hoare triple consists of a precondition, a command, and a postcondition. -/
structure Triple (Aux : Type v) (State : Type u) where
  pre : Assertion Aux State
  command : Cmd State
  post : Assertion Aux State

/-- Partial correctness: a triple `⟨P, c, Q⟩` is valid when, for every auxiliary value `z` and all
states `s` and `t`, if `P z s` holds and `c`, run with procedure body `body`, can terminate in `t`
from `s`, then `Q z t` holds. -/
def Valid {Aux : Type v} {State : Type u} (body : Cmd State)
    (triple : Triple Aux State) : Prop :=
  ∀ (z : Aux) (s t : State), triple.pre z s → Exec body triple.command s t → triple.post z t

/-- Partial correctness at depth `n`: a triple `⟨P, c, Q⟩` is valid at depth `n` when, for every
auxiliary value `z` and all states `s` and `t`, if `P z s` holds and `ExecAt body n c s t`, then
`Q z t` holds. -/
def ValidAt {Aux : Type v} {State : Type u} (body : Cmd State)
    (n : Nat) (triple : Triple Aux State) : Prop :=
  ∀ (z : Aux) (s t : State),
    triple.pre z s → ExecAt body n triple.command s t → triple.post z t

/-- Contextual validity: if every triple in the context is valid, then the triple is valid. -/
def ContextValid {Aux : Type v} {State : Type u} (body : Cmd State)
    (context : Set (Triple Aux State)) (triple : Triple Aux State) : Prop :=
  (∀ assumed ∈ context, Valid body assumed) → Valid body triple

/-- Contextual validity at depth `n`: if every triple in the context is valid at depth `n`, then the
triple is valid at depth `n`. -/
def ContextValidAt {Aux : Type v} {State : Type u} (body : Cmd State)
    (n : Nat) (context : Set (Triple Aux State)) (triple : Triple Aux State) : Prop :=
  (∀ assumed ∈ context, ValidAt body n assumed) → ValidAt body n triple

/-- Derivability `Derivable body C ⟨P, c, Q⟩` in the partial-correctness calculus with context `C`:
the least relation closed under these rules, where `P ∧ b` stands for `fun z s => P z s ∧ b s`.
`action`: `⟨fun z s => ∀ t ∈ f s, Q z t, action f, Q⟩` in any context; `seq`: from `⟨P, c₁, R⟩` and
`⟨R, c₂, Q⟩` infer `⟨P, seq c₁ c₂, Q⟩`; `ite`: from `⟨P ∧ b, c₁, Q⟩` and `⟨P ∧ ¬ b, c₂, Q⟩` infer
`⟨P, ite b c₁ c₂, Q⟩`; `while`: from `⟨P ∧ b, c, P⟩` infer `⟨P, while b c, P ∧ ¬ b⟩`; `consequence`
(Nipkow's rule): from `⟨P', c, Q'⟩` infer `⟨P, c, Q⟩` when, for all states `s` and `t`,
`∀ z, P' z s → Q' z t` implies `∀ z, P z s → Q z t`; `assumption`: the context `{⟨P, call, Q⟩}`
derives `⟨P, call, Q⟩`; `recursion`: if `{⟨P, call, Q⟩}` derives `⟨P, body, Q⟩`, then the empty
context derives `⟨P, call, Q⟩`. -/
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
