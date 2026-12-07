/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Foundations.Semantics.LTS.Basic

@[expose] public section

namespace Cslib.CSP

universe u v w

/-- Extended CSP syntax. `var` uses de Bruijn indices for process identifiers.
In `prefix A k`, `A = comms(e)` and `k a = subs(a, e, P)`: the event-bound
identifiers are represented by a functional continuation after their substitution.
`choice I h P` represents the nonempty set of branches `Set.range P`.
`Term.setChoice` accepts any nonempty set of existing terms, lifting the syntax
universe to hold its index type. No finite branching assumption is made. -/
inductive Term (Event : Type v) : Type (max (u + 1) v) where
  | var (index : Nat)
  | stop
  | skip
  | omega
  | prefix (A : Set Event) (k : A → Term Event)
  | internal (P Q : Term Event)
  | choice (I : Type u) (h : Nonempty I) (P : I → Term Event)
  | external (P Q : Term Event)
  | parallel (X : Set Event) (P Q : Term Event)
  | hiding (B : Set Event) (P : Term Event)
  | renaming (R : Event → Event → Prop) (h : Relator.LeftTotal R) (P : Term Event)
  | sequential (P Q : Term Event)
  | recursion (P : Term Event)

/-- Embed syntax into a larger branch universe without changing any operator. -/
def Term.lift {Event : Type v} : Term.{u, v} Event → Term.{max u w, v} Event
  | .var n => .var n
  | .stop => .stop
  | .skip => .skip
  | .omega => .omega
  | .prefix A k => .prefix A (fun a => Term.lift (k a))
  | .choice I h P => .choice (ULift.{w} I)
      (h.elim fun i => ⟨ULift.up i⟩) (fun i => Term.lift (P i.down))
  | .internal P Q => .internal (Term.lift P) (Term.lift Q)
  | .external P Q => .external (Term.lift P) (Term.lift Q)
  | .parallel X P Q => .parallel X (Term.lift P) (Term.lift Q)
  | .hiding B P => .hiding B (Term.lift P)
  | .renaming R h P => .renaming R h (Term.lift P)
  | .sequential P Q => .sequential (Term.lift P) (Term.lift Q)
  | .recursion P => .recursion (Term.lift P)

/-- Internal choice over any nonempty set of terms, in a sufficiently large syntax universe. -/
def Term.setChoice {Event : Type v} (S : Set (Term.{u, v} Event)) (h : S.Nonempty) :
    Term.{max (u + 1) v, v} Event :=
  .choice S h.to_subtype (fun P => Term.lift.{u, v, max (u + 1) v} P.val)

/-- Ordinary CSP terms contain no terminated-state constant. -/
def Term.Ordinary {Event : Type v} : Term.{u, v} Event → Prop
  | .omega => False
  | .prefix _ k => ∀ a, (k a).Ordinary
  | .choice _ _ P => ∀ i, (P i).Ordinary
  | .internal P Q | .external P Q | .parallel _ P Q | .sequential P Q =>
      P.Ordinary ∧ Q.Ordinary
  | .hiding _ P | .renaming _ _ P | .recursion P => P.Ordinary
  | .var _ | .stop | .skip => True

/-- All process identifiers are bound by one of the enclosing recursion binders. -/
def Term.Scoped {Event : Type v} (depth : Nat) : Term.{u, v} Event → Prop
  | .var n => n < depth
  | .prefix _ k => ∀ a, (k a).Scoped depth
  | .choice _ _ P => ∀ i, (P i).Scoped depth
  | .internal P Q | .external P Q | .parallel _ P Q | .sequential P Q =>
      P.Scoped depth ∧ Q.Scoped depth
  | .hiding _ P | .renaming _ _ P => P.Scoped depth
  | .recursion P => P.Scoped (depth + 1)
  | .stop | .skip | .omega => True

abbrev State (Event : Type v) := {P : Term.{u, v} Event // P.Scoped 0}

/-- Shift free process indices, preserving the indices bound inside the term. -/
def Term.shift {Event : Type v} (amount cutoff : Nat) :
    Term.{u, v} Event → Term.{u, v} Event
  | .var n => .var (if cutoff ≤ n then n + amount else n)
  | .prefix A k => .prefix A (fun a => (k a).shift amount cutoff)
  | .choice I h P => .choice I h (fun i => (P i).shift amount cutoff)
  | .internal P Q => .internal (P.shift amount cutoff) (Q.shift amount cutoff)
  | .external P Q => .external (P.shift amount cutoff) (Q.shift amount cutoff)
  | .parallel X P Q => .parallel X (P.shift amount cutoff) (Q.shift amount cutoff)
  | .sequential P Q => .sequential (P.shift amount cutoff) (Q.shift amount cutoff)
  | .hiding B P => .hiding B (P.shift amount cutoff)
  | .renaming R h P => .renaming R h (P.shift amount cutoff)
  | .recursion P => .recursion (P.shift amount (cutoff + 1))
  | .stop => .stop
  | .skip => .skip
  | .omega => .omega

/-- Capture-avoiding substitution removing binder `index` and inserting `replacement`. -/
def Term.substitute {Event : Type v} (P : Term.{u, v} Event) (index : Nat)
    (replacement : Term.{u, v} Event) : Term.{u, v} Event := match P with
  | .var n => if n < index then .var n else
      if n = index then replacement.shift index 0 else .var (n - 1)
  | .prefix A k => .prefix A (fun a => (k a).substitute index replacement)
  | .choice I h P => .choice I h (fun i => (P i).substitute index replacement)
  | .internal P Q => .internal (P.substitute index replacement) (Q.substitute index replacement)
  | .external P Q => .external (P.substitute index replacement) (Q.substitute index replacement)
  | .parallel X P Q =>
      .parallel X (P.substitute index replacement) (Q.substitute index replacement)
  | .sequential P Q =>
      .sequential (P.substitute index replacement) (Q.substitute index replacement)
  | .hiding B P => .hiding B (P.substitute index replacement)
  | .renaming R h P => .renaming R h (P.substitute index replacement)
  | .recursion P => .recursion (P.substitute (index + 1) replacement)
  | .stop => .stop
  | .skip => .skip
  | .omega => .omega

/-- A single firing-rule application with premises in `T`.
Labels `none`, `some none`, and `some (some a)` are respectively τ, ✓, and a. -/
inductive Fires {Event : Type v}
    (T : Term.{u, v} Event → Option (Option Event) → Term.{u, v} Event → Prop) :
    Term.{u, v} Event → Option (Option Event) → Term.{u, v} Event → Prop where
  | skip : Fires T .skip (some none) .omega
  | prefix {A : Set Event} {k : A → Term Event} (a : A) :
      Fires T (.prefix A k) (some (some a.val)) (k a)
  | internalLeft {P Q : Term Event} : Fires T (.internal P Q) none P
  | internalRight {P Q : Term Event} : Fires T (.internal P Q) none Q
  | choice {I : Type u} {h : Nonempty I} {P : I → Term Event} (i : I) :
      Fires T (.choice I h P) none (P i)
  | recursion {P : Term Event} :
      Fires T (.recursion P) none (P.substitute 0 (.recursion P))
  | externalSilentLeft {P P' Q : Term Event} :
      T P none P' → Fires T (.external P Q) none (.external P' Q)
  | externalSilentRight {P Q Q' : Term Event} :
      T Q none Q' → Fires T (.external P Q) none (.external P Q')
  | externalActionLeft {P P' Q : Term Event} {a : Option Event} :
      T P (some a) P' → Fires T (.external P Q) (some a) P'
  | externalActionRight {P Q Q' : Term Event} {a : Option Event} :
      T Q (some a) Q' → Fires T (.external P Q) (some a) Q'
  | sequentialStep {P P' Q : Term Event} {x : Option (Option Event)} :
      T P x P' → x ≠ some none →
      Fires T (.sequential P Q) x (.sequential P' Q)
  | sequentialTermination {P P' Q : Term Event} :
      T P (some none) P' → Fires T (.sequential P Q) none Q
  | hidingStep {P P' : Term Event} {B : Set Event} {x : Option (Option Event)} :
      T P x P' → x ≠ some none → (∀ a ∈ B, x ≠ some (some a)) →
      Fires T (.hiding B P) x (.hiding B P')
  | hidingEvent {P P' : Term Event} {B : Set Event} {a : Event} :
      T P (some (some a)) P' → a ∈ B → Fires T (.hiding B P) none (.hiding B P')
  | hidingTermination {P P' : Term Event} {B : Set Event} :
      T P (some none) P' → Fires T (.hiding B P) (some none) .omega
  | renamingSilent {P P' : Term Event} {R : Event → Event → Prop}
      {h : Relator.LeftTotal R} :
      T P none P' → Fires T (.renaming R h P) none (.renaming R h P')
  | renamingEvent {P P' : Term Event} {R : Event → Event → Prop}
      {h : Relator.LeftTotal R} {a b : Event} :
      T P (some (some a)) P' → R a b →
      Fires T (.renaming R h P) (some (some b)) (.renaming R h P')
  | renamingTermination {P P' : Term Event} {R : Event → Event → Prop}
      {h : Relator.LeftTotal R} :
      T P (some none) P' → Fires T (.renaming R h P) (some none) .omega
  | parallelSilentLeft {P P' Q : Term Event} {X : Set Event} :
      T P none P' → Fires T (.parallel X P Q) none (.parallel X P' Q)
  | parallelSilentRight {P Q Q' : Term Event} {X : Set Event} :
      T Q none Q' → Fires T (.parallel X P Q) none (.parallel X P Q')
  | parallelEventLeft {P P' Q : Term Event} {X : Set Event} {a : Event} :
      T P (some (some a)) P' → a ∉ X →
      Fires T (.parallel X P Q) (some (some a)) (.parallel X P' Q)
  | parallelEventRight {P Q Q' : Term Event} {X : Set Event} {a : Event} :
      T Q (some (some a)) Q' → a ∉ X →
      Fires T (.parallel X P Q) (some (some a)) (.parallel X P Q')
  | parallelSynchronize {P P' Q Q' : Term Event} {X : Set Event} {a : Event} :
      T P (some (some a)) P' → T Q (some (some a)) Q' → a ∈ X →
      Fires T (.parallel X P Q) (some (some a)) (.parallel X P' Q')
  | parallelTerminationLeft {P P' Q : Term Event} {X : Set Event} :
      T P (some none) P' → Fires T (.parallel X P Q) none (.parallel X .omega Q)
  | parallelTerminationRight {P Q Q' : Term Event} {X : Set Event} :
      T Q (some none) Q' → Fires T (.parallel X P Q) none (.parallel X P .omega)
  | parallelTerminated {X : Set Event} :
      Fires T (.parallel X .omega .omega) (some none) .omega

def liftedTr {Event : Type v} (lts : LTS (State.{u, v} Event) (Option (Option Event)))
    (P : Term.{u, v} Event) (x : Option (Option Event)) (Q : Term.{u, v} Event) : Prop :=
  ∃ hP : P.Scoped 0, ∃ hQ : Q.Scoped 0, lts.Tr ⟨P, hP⟩ x ⟨Q, hQ⟩

/-- Add only identity pairs outside the original relation's domain. -/
def completeRenaming {Event : Type v} (R : Event → Event → Prop) (a b : Event) : Prop :=
  R a b ∨ (a ∉ Relation.dom R ∧ b = a)

theorem completeRenaming_total {Event : Type v} (R : Event → Event → Prop) :
    Relator.LeftTotal (completeRenaming R) := by
  classical
  intro a
  by_cases h : ∃ b, R a b
  · obtain ⟨b, hb⟩ := h
    exact ⟨b, Or.inl hb⟩
  · exact ⟨a, Or.inr ⟨h, rfl⟩⟩

/-- The source's possibly partial relational renaming, with `none` representing Ω. -/
def sourceRenaming {Event : Type v}
    (lts : LTS (State.{u, v} Event) (Option (Option Event))) (R : Event → Event → Prop) :
    LTS (Option (State.{u, v} Event)) (Option (Option Event)) where
  Tr P x Q := match P, x, Q with
    | some p, none, some q => lts.Tr p none q
    | some p, some (some b), some q => ∃ a, lts.Tr p (some (some a)) q ∧ R a b
    | some p, some none, none => ∃ q, lts.Tr p (some none) q
    | _, _, _ => False

def representRenaming {Event : Type v} (R : Event → Event → Prop) :
    Option (State.{u, v} Event) → Term.{u, v} Event
  | none => .omega
  | some p => .renaming (completeRenaming R) (completeRenaming_total R) p.val

/-- The least firing semantics on closed extended terms, together with the source's
partial-renaming representation. `exact` includes preservation of closedness;
`least` excludes transitions that have no finite derivation from the firing rules. -/
structure OperationalSemantics (Event : Type v) where
  lts : LTS (State.{u, v} Event) (Option (Option Event))
  exact : ∀ (P Q : Term.{u, v} Event) (x : Option (Option Event)),
    liftedTr lts P x Q ↔ P.Scoped 0 ∧ Fires (liftedTr lts) P x Q
  least : ∀ (T : Term.{u, v} Event → Option (Option Event) → Term.{u, v} Event → Prop),
    (∀ P x Q, P.Scoped 0 → Fires T P x Q → T P x Q) →
    ∀ P x Q, liftedTr lts P x Q → T P x Q
  stopTerminal : lts.IsTerminal ⟨.stop, trivial⟩
  omegaTerminal : lts.IsTerminal ⟨.omega, trivial⟩
  renamingRepresentation : ∀ (R : Event → Event → Prop) (p : State.{u, v} Event),
    (∀ q, lts.CanReach p q → ∀ a q', lts.Tr q (some (some a)) q' → a ∈ Relation.dom R) →
    ∀ s, (sourceRenaming lts R).CanReach (some p) s →
    ∀ (x : Option (Option Event)) (Q : Term.{u, v} Event),
      liftedTr lts (representRenaming R s) x Q ↔
        ∃ s', (sourceRenaming lts R).Tr s x s' ∧ Q = representRenaming R s'

/-- **The operational semantics of CSP.** Construct the labelled transition system
on closed extended CSP terms with exactly the least transitions generated by all
the rules in `Fires`, including both symmetric external-choice and parallel rules.
STOP and Ω have no transitions; SKIP terminates to Ω. The ordinary syntax excludes
Ω, while extended states allow it inside compositions. Prefix communication sets
and their event-substituted continuations are retained, and recursion unfolds by
capture-avoiding process substitution. Internal choice ranges over arbitrary
nonempty families. `Term.setChoice S h` represents every nonempty set `S`
of existing terms by its subtype and universe-lifted inclusion.

Relational renaming is not assumed to be functional. When the original relation's
domain covers all ordinary events the operand can perform, completing it with
identity pairs outside that domain gives exactly the same transitions under
`representRenaming`, at every reachable source-renaming state. The added pairs
cannot fire under the stated domain condition.

Source: A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997,
author's revised edition 2005, §3.2.3 and §7.3, “Firing rules for CSP”,
https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf. -/
def_wanted operationalSemantics (Event : Type v) : OperationalSemantics.{u, v} Event

end Cslib.CSP
