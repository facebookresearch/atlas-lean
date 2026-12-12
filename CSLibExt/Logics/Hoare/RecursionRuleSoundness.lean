/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Insert

/-!
# Soundness of Hoare logic with a recursive procedure

The language and partial-correctness calculus follow T. Nipkow,
"Hoare logics for recursive procedures and unbounded nondeterminism",
CSL 2002, LNCS 2471, Sections 2–3.

This module defines commands with one parameterless procedure (`Cmd`), terminating big-step
executions (`Exec`), call-depth-indexed executions (`ExecAt`), assertions and Hoare triples
(`Assertion`, `Triple`), validity and contextual validity, both plain and at call depth `n`
(`Valid`, `ValidAt`, `ContextValid`, `ContextValidAt`), and derivability in the
partial-correctness calculus (`Derivable`). The main result, `derivable_contextualSoundness`,
states that every derivable contextual judgement is contextually valid at every call depth
and for ordinary terminating execution.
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

/-- Every depth-indexed execution is an ordinary terminating execution, by induction on the
depth-indexed derivation. -/
private theorem execAt_to_exec {State : Type u} (body : Cmd State) (n : Nat) (c : Cmd State)
    (s t : State) (h : ExecAt body n c s t) : Exec body c s t := by
  induction h with
  | action h => exact Exec.action h
  | seq _ _ ih₁ ih₂ => exact Exec.seq ih₁ ih₂
  | iteTrue hb _ ih => exact Exec.iteTrue hb ih
  | iteFalse hb _ ih => exact Exec.iteFalse hb ih
  | whileFalse hb => exact Exec.whileFalse hb
  | whileTrue hb _ _ ih₁ ih₂ => exact Exec.whileTrue hb ih₁ ih₂
  | call _ ih => exact Exec.call ih

/-- Depth-indexed executions are monotone in the depth index: an execution at depth `n` is also
an execution at every greater depth `m`. -/
private theorem execAt_mono {State : Type u} (body : Cmd State) {n : Nat} (m : Nat)
    {c : Cmd State} {s t : State} (hle : n ≤ m) (h : ExecAt body n c s t) :
    ExecAt body m c s t := by
  induction h generalizing m with
  | action h => exact ExecAt.action h
  | seq _ _ ih₁ ih₂ => exact ExecAt.seq (ih₁ m hle) (ih₂ m hle)
  | iteTrue hb _ ih => exact ExecAt.iteTrue hb (ih m hle)
  | iteFalse hb _ ih => exact ExecAt.iteFalse hb (ih m hle)
  | whileFalse hb => exact ExecAt.whileFalse hb
  | whileTrue hb _ _ ih₁ ih₂ => exact ExecAt.whileTrue hb (ih₁ m hle) (ih₂ m hle)
  | call _ ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
      exact ExecAt.call (ih k (Nat.le_of_succ_le_succ hle))

/-- Every terminating execution runs at some call depth, by induction on the execution
derivation; derivations combined by sequencing or loop iteration are joined at the maximum
of their depths using monotonicity. -/
private theorem exec_to_execAt {State : Type u} (body : Cmd State) (c : Cmd State) (s t : State)
    (h : Exec body c s t) : ∃ n, ExecAt body n c s t := by
  induction h with
  | action h => exact ⟨0, ExecAt.action h⟩
  | seq _ _ ih₁ ih₂ =>
      obtain ⟨n₁, e₁⟩ := ih₁
      obtain ⟨n₂, e₂⟩ := ih₂
      exact ⟨max n₁ n₂, ExecAt.seq (execAt_mono body (max n₁ n₂) (Nat.le_max_left n₁ n₂) e₁)
        (execAt_mono body (max n₁ n₂) (Nat.le_max_right n₁ n₂) e₂)⟩
  | iteTrue hb _ ih =>
      obtain ⟨n, e⟩ := ih
      exact ⟨n, ExecAt.iteTrue hb e⟩
  | iteFalse hb _ ih =>
      obtain ⟨n, e⟩ := ih
      exact ⟨n, ExecAt.iteFalse hb e⟩
  | whileFalse hb => exact ⟨0, ExecAt.whileFalse hb⟩
  | whileTrue hb _ _ ih₁ ih₂ =>
      obtain ⟨n₁, e₁⟩ := ih₁
      obtain ⟨n₂, e₂⟩ := ih₂
      exact ⟨max n₁ n₂,
        ExecAt.whileTrue hb (execAt_mono body (max n₁ n₂) (Nat.le_max_left n₁ n₂) e₁)
          (execAt_mono body (max n₁ n₂) (Nat.le_max_right n₁ n₂) e₂)⟩
  | call _ ih =>
      obtain ⟨n, e⟩ := ih
      exact ⟨n + 1, ExecAt.call e⟩

/-- Plain validity implies validity at every depth, since every depth-indexed execution is an
ordinary terminating execution. -/
private theorem validAt_of_valid {Aux : Type v} {State : Type u} (body : Cmd State) (n : Nat)
    (tr : Triple Aux State) (h : Valid body tr) : ValidAt body n tr := by
  intro z s t hP hexec
  exact h z s t hP (execAt_to_exec body n tr.command s t hexec)

/-- The while rule preserves validity at depth `n`: if the body preserves `P` under guard `b`,
then the loop establishes `P` with a false guard. The proof is by induction on the
depth-indexed execution derivation with the depth and loop command fixed, so the motive
carries both equations and impossible cases are discharged by constructor discrimination. -/
private theorem validAt_while_aux {Aux : Type v} {State : Type u} (body : Cmd State) (n : Nat)
    (P : Assertion Aux State) (b : State → Prop) (c : Cmd State)
    (hbody : ValidAt body n ⟨fun z s => P z s ∧ b s, c, P⟩) (z : Aux) (s t : State)
    (hPs : P z s) (hexec : ExecAt body n (.while b c) s t) : P z t ∧ ¬ b t := by
  refine ExecAt.rec
    (motive := fun (n' : Nat) (c' : Cmd State) (s' t' : State) (_ : ExecAt body n' c' s' t') =>
      n = n' → c' = .while b c → P z s' → P z t' ∧ ¬ b t')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hexec rfl rfl hPs
  · intro _ _ _ _ _ _ heq _
    nomatch heq
  · intro _ _ _ _ _ _ _ _ _ _ _ heq _
    nomatch heq
  · intro _ _ _ _ _ _ _ _ _ _ heq _
    nomatch heq
  · intro _ _ _ _ _ _ _ _ _ _ heq _
    nomatch heq
  · intro _ _ _ _ hb heq_n heq hPs'
    subst heq_n
    simp only [Cmd.while.injEq] at heq
    obtain ⟨rfl, _⟩ := heq
    exact ⟨hPs', hb⟩
  · intro _ _ _ _ _ _ hb h₁ _ _ ih₂ heq_n heq hPs'
    subst heq_n
    simp only [Cmd.while.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ih₂ rfl rfl (hbody z _ _ ⟨hPs', hb⟩ h₁)
  · intro _ _ _ _ _ _ heq _
    nomatch heq

/-- Every derivable contextual judgement is contextually valid at every call depth, by induction
on the derivation. The recursion case additionally inducts on the depth: depth zero is vacuous
for calls, and the successor case applies the derivation induction hypothesis at the smaller
depth with the depth induction hypothesis as the assumed triple. -/
private theorem derivable_contextValidAt {Aux : Type v} {State : Type u} (body : Cmd State)
    (C : Set (Triple Aux State)) (tr : Triple Aux State) (h : Derivable body C tr) :
    ∀ n, ContextValidAt body n C tr := by
  induction h with
  | action C f Q =>
      intro n hctx z s t hP hexec
      cases hexec with
      | action hmem => exact hP t hmem
  | seq _ _ ih₁ ih₂ =>
      intro n hctx z s r hP hexec
      cases hexec with
      | seq e₁ e₂ => exact ih₂ n hctx z _ r (ih₁ n hctx z s _ hP e₁) e₂
  | ite _ _ ih₁ ih₂ =>
      intro n hctx z s t hP hexec
      cases hexec with
      | iteTrue hb e => exact ih₁ n hctx z s t ⟨hP, hb⟩ e
      | iteFalse hb e => exact ih₂ n hctx z s t ⟨hP, hb⟩ e
  | «while» _ ih =>
      intro n hctx z s t hP hexec
      exact validAt_while_aux body n _ _ _ (ih n hctx) z s t hP hexec
  | consequence _ hcon ih =>
      intro n hctx z s t hP hexec
      exact hcon s t (fun z' hP' => ih n hctx z' s t hP' hexec) z hP
  | assumption =>
      intro n hctx
      exact hctx _ rfl
  | recursion _ ih =>
      intro n
      induction n with
      | zero =>
          intro hctx z s t hP hexec
          cases hexec
      | succ n ihN =>
          intro hctx z s t hP hexec
          cases hexec with
          | call e =>
              refine ih n ?_ z s t hP e
              intro a ha
              rw [Set.mem_singleton_iff] at ha
              subst ha
              exact ihN (fun a hm => absurd hm (Set.notMem_empty a))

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
public theorem derivable_contextualSoundness {Aux : Type v} {State : Type u}
    (body : Cmd State) (C : Set (Triple Aux State)) (P Q : Assertion Aux State)
    (c : Cmd State) (h : Derivable body C ⟨P, c, Q⟩) :
    (∀ n : Nat, ContextValidAt body n C ⟨P, c, Q⟩) ∧ ContextValid body C ⟨P, c, Q⟩
    := by
  refine ⟨derivable_contextValidAt body C ⟨P, c, Q⟩ h, ?_⟩
  intro hctx z s t hP hexec
  obtain ⟨n, hn⟩ := exec_to_execAt body c s t hexec
  exact derivable_contextValidAt body C ⟨P, c, Q⟩ h n
    (fun a ha => validAt_of_valid body n a (hctx a ha)) z s t hP hn

end Cslib.RecursiveHoare
