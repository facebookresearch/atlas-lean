/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from fairinternal/formal-math at `9db2af32bec4c1fe1731f17c030e9410961257ed`.
Original formalization by Zeina Migeed (@migeed-z); ported with permission.
-/

/-
# Strong laws for CCS static operators
-/
module

public import CSLibExt.Languages.CCS.StaticOperators

/-!
# Strong laws for CCS static operators

This file develops the standard strong-equivalence equations for finite CCS
restriction and relabelling.  Both operators preserve termination and
nondeterministic choice.  Restriction either preserves or suppresses a
prefixed transition according to its channel set, while relabelling transforms
the prefix label.  Empty restriction and empty relabelling are identities, and
restrictions with extensionally equal blocked-name sets are equivalent.

The equations follow Robin Milner, *Communication and Concurrency*, Prentice
Hall, 1989, Chapters 2--3 (ISBN 978-0-13-115007-2).
-/

@[expose] public section

namespace Cslib.CCS.StaticProcess

open Cslib.LTS

variable {Name : Type*} [DecidableEq Name]

/-- Close an explicitly supplied family of equations under equality. -/
def EquationClosure (equation : StaticProcess Name → StaticProcess Name → Prop) :
    StaticProcess Name → StaticProcess Name → Prop :=
  fun left right => left = right ∨ equation left right

/-- Prove a family of equations by matching one transition in either
direction and returning another equation instance for the derivatives. -/
theorem equationClosure_isBisimulation
    {equation : StaticProcess Name → StaticProcess Name → Prop}
    (hforward : ∀ ⦃left right action next⦄, equation left right →
      Step left action next →
      ∃ next', Step right action next' ∧ EquationClosure equation next next')
    (hbackward : ∀ ⦃left right action next⦄, equation left right →
      Step right action next →
      ∃ next', Step left action next' ∧ EquationClosure equation next' next) :
    lts.IsHomBisimulation (EquationClosure equation) := by
  intro left right hrel action
  constructor
  · intro next hstep
    rcases hrel with rfl | hrel
    · exact ⟨next, hstep, Or.inl rfl⟩
    · exact hforward hrel hstep
  · intro next hstep
    rcases hrel with rfl | hrel
    · exact ⟨next, hstep, Or.inl rfl⟩
    · exact hbackward hrel hstep

/-- Two processes with exactly the same outgoing transitions, i.e. every step of
`first` is a step of `second` and conversely, are strongly bisimilar. -/
private theorem homBisimilarity_of_steps {first second : StaticProcess Name}
    (hforward : ∀ ⦃action next⦄, Step first action next → Step second action next)
    (hbackward : ∀ ⦃action next⦄, Step second action next → Step first action next) :
    lts.HomBisimilarity first second := by
  apply Cslib.LTS.HomBisimilarity.of_image_eq
  funext action
  apply Set.ext
  intro next
  change Step first action next ↔ Step second action next
  exact ⟨fun hstep => hforward hstep, fun hstep => hbackward hstep⟩

/-- Restriction preserves terminated processes. -/
theorem restriction_nil (blocked : List Name) :
    lts.HomBisimilarity (.restriction blocked .nil) .nil := by
  refine homBisimilarity_of_steps ?_ ?_
  · intro action next hstep
    rw [restriction_step_iff] at hstep
    obtain ⟨_, hnil, _, _⟩ := hstep
    exact False.elim (nil_no_step hnil)
  · intro action next hstep
    exact False.elim (nil_no_step hstep)

/-- An allowed prefix passes through restriction. -/
theorem restriction_prefix_of_allowed (blocked : List Name) (action : Label Name)
    (continuation : StaticProcess Name) (allowed : Allowed blocked action) :
    lts.HomBisimilarity (.restriction blocked (.prefix action continuation))
      (.prefix action (.restriction blocked continuation)) := by
  refine homBisimilarity_of_steps ?_ ?_
  · intro label next hstep
    rw [restriction_step_iff] at hstep
    obtain ⟨next', hprefix, _, rfl⟩ := hstep
    rw [prefix_step_iff] at hprefix
    obtain ⟨rfl, rfl⟩ := hprefix
    exact .prefix _ _
  · intro label next hstep
    rw [prefix_step_iff] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact .restrict (.prefix _ _) allowed

/-- A blocked prefix has no transition and is strongly equivalent to
termination. -/
theorem restriction_prefix_of_blocked (blocked : List Name) (action : Label Name)
    (continuation : StaticProcess Name) (blockedAction : ¬Allowed blocked action) :
    lts.HomBisimilarity (.restriction blocked (.prefix action continuation)) .nil := by
  refine homBisimilarity_of_steps ?_ ?_
  · intro label next hstep
    rw [restriction_step_iff] at hstep
    obtain ⟨next', hprefix, allowed, rfl⟩ := hstep
    rw [prefix_step_iff] at hprefix
    exact False.elim (blockedAction (hprefix.1 ▸ allowed))
  · intro label next hstep
    exact False.elim (nil_no_step hstep)

/-- Restriction distributes over finite nondeterministic choice. -/
theorem restriction_choice (blocked : List Name) (left right : StaticProcess Name) :
    lts.HomBisimilarity (.restriction blocked (.choice left right))
      (.choice (.restriction blocked left) (.restriction blocked right)) := by
  refine homBisimilarity_of_steps ?_ ?_
  · intro action next hstep
    rw [restriction_step_iff] at hstep
    obtain ⟨next', hchoice, allowed, rfl⟩ := hstep
    rw [choice_step_iff] at hchoice
    rcases hchoice with hleft | hright
    · exact .choiceLeft (.restrict hleft allowed)
    · exact .choiceRight (.restrict hright allowed)
  · intro action next hstep
    rw [choice_step_iff] at hstep
    rcases hstep with hleft | hright
    · rw [restriction_step_iff] at hleft
      obtain ⟨next', hnext, allowed, rfl⟩ := hleft
      exact .restrict (.choiceLeft hnext) allowed
    · rw [restriction_step_iff] at hright
      obtain ⟨next', hnext, allowed, rfl⟩ := hright
      exact .restrict (.choiceRight hnext) allowed

/-- Empty restriction is a strong identity on every process. -/
theorem restriction_empty (process : StaticProcess Name) :
    lts.HomBisimilarity (.restriction [] process) process := by
  let equation : StaticProcess Name → StaticProcess Name → Prop := fun left right =>
    ∃ current, left = .restriction [] current ∧ right = current
  refine ⟨EquationClosure equation, Or.inr ⟨process, rfl, rfl⟩,
    equationClosure_isBisimulation ?_ ?_⟩
  · rintro left right action next ⟨current, rfl, rfl⟩ hstep
    rw [restriction_step_iff] at hstep
    obtain ⟨next', hnext, _, rfl⟩ := hstep
    exact ⟨next', hnext, Or.inr ⟨next', rfl, rfl⟩⟩
  · rintro left right action next ⟨current, rfl, rfl⟩ hstep
    exact ⟨.restriction [] next, .restrict hstep (by cases action <;> simp [Allowed]),
      Or.inr ⟨next, rfl, rfl⟩⟩

/-- Restrictions with the same blocked-name membership are strongly
equivalent. -/
theorem restriction_congr_list {first second : List Name}
    (same : ∀ name, name ∈ first ↔ name ∈ second) (process : StaticProcess Name) :
    lts.HomBisimilarity (.restriction first process) (.restriction second process) := by
  let equation : StaticProcess Name → StaticProcess Name → Prop := fun left right =>
    ∃ current, left = .restriction first current ∧ right = .restriction second current
  have allowed_iff (action : Label Name) : Allowed first action ↔ Allowed second action := by
    cases action with
    | tau => simp
    | input name => simpa using not_congr (same name)
    | output name => simpa using not_congr (same name)
  refine ⟨EquationClosure equation, Or.inr ⟨process, rfl, rfl⟩,
    equationClosure_isBisimulation ?_ ?_⟩
  · rintro left right action next ⟨current, rfl, rfl⟩ hstep
    rw [restriction_step_iff] at hstep
    obtain ⟨next', hnext, allowed, rfl⟩ := hstep
    exact ⟨.restriction second next', .restrict hnext ((allowed_iff action).mp allowed),
      Or.inr ⟨next', rfl, rfl⟩⟩
  · rintro left right action next ⟨current, rfl, rfl⟩ hstep
    rw [restriction_step_iff] at hstep
    obtain ⟨next', hnext, allowed, rfl⟩ := hstep
    exact ⟨.restriction first next', .restrict hnext ((allowed_iff action).mpr allowed),
      Or.inr ⟨next', rfl, rfl⟩⟩

/-- Relabelling preserves terminated processes. -/
theorem relabelling_nil (rename : Relabelling Name) :
    lts.HomBisimilarity (.relabelling rename .nil) .nil := by
  refine homBisimilarity_of_steps ?_ ?_
  · intro action next hstep
    rw [relabelling_step_iff] at hstep
    obtain ⟨_, _, hnil, _, _⟩ := hstep
    exact False.elim (nil_no_step hnil)
  · intro action next hstep
    exact False.elim (nil_no_step hstep)

/-- Relabelling transforms a prefix label. -/
theorem relabelling_prefix (rename : Relabelling Name) (action : Label Name)
    (continuation : StaticProcess Name) :
    lts.HomBisimilarity (.relabelling rename (.prefix action continuation))
      (.prefix (relabelAction rename action) (.relabelling rename continuation)) := by
  refine homBisimilarity_of_steps ?_ ?_
  · intro label next hstep
    rw [relabelling_step_iff] at hstep
    obtain ⟨sourceAction, next', hprefix, rfl, rfl⟩ := hstep
    rw [prefix_step_iff] at hprefix
    obtain ⟨rfl, rfl⟩ := hprefix
    exact .prefix _ _
  · intro label next hstep
    rw [prefix_step_iff] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    exact .relabel (.prefix _ _)

/-- Relabelling distributes over finite nondeterministic choice. -/
theorem relabelling_choice (rename : Relabelling Name) (left right : StaticProcess Name) :
    lts.HomBisimilarity (.relabelling rename (.choice left right))
      (.choice (.relabelling rename left) (.relabelling rename right)) := by
  refine homBisimilarity_of_steps ?_ ?_
  · intro action next hstep
    rw [relabelling_step_iff] at hstep
    obtain ⟨sourceAction, next', hchoice, rfl, rfl⟩ := hstep
    rw [choice_step_iff] at hchoice
    rcases hchoice with hleft | hright
    · exact .choiceLeft (.relabel hleft)
    · exact .choiceRight (.relabel hright)
  · intro action next hstep
    rw [choice_step_iff] at hstep
    rcases hstep with hleft | hright
    · rw [relabelling_step_iff] at hleft
      obtain ⟨sourceAction, next', hnext, rfl, rfl⟩ := hleft
      exact .relabel (.choiceLeft hnext)
    · rw [relabelling_step_iff] at hright
      obtain ⟨sourceAction, next', hnext, rfl, rfl⟩ := hright
      exact .relabel (.choiceRight hnext)

/-- Empty relabelling is a strong identity on every process. -/
theorem relabelling_empty (process : StaticProcess Name) :
    lts.HomBisimilarity (.relabelling ⟨[]⟩ process) process := by
  let equation : StaticProcess Name → StaticProcess Name → Prop := fun left right =>
    ∃ current, left = .relabelling ⟨[]⟩ current ∧ right = current
  have unchanged (action : Label Name) : relabelAction (Relabelling.mk []) action = action := by
    cases action <;> simp [relabelAction, Relabelling.apply, Relabelling.applyEntries,
      VisibleLabel.toLabel, VisibleLabel.complement]
  refine ⟨EquationClosure equation, Or.inr ⟨process, rfl, rfl⟩,
    equationClosure_isBisimulation ?_ ?_⟩
  · rintro left right action next ⟨current, rfl, rfl⟩ hstep
    rw [relabelling_step_iff] at hstep
    obtain ⟨sourceAction, next', hnext, actionEq, rfl⟩ := hstep
    rw [unchanged] at actionEq
    subst sourceAction
    exact ⟨next', hnext, Or.inr ⟨next', rfl, rfl⟩⟩
  · rintro left right action next ⟨current, rfl, rfl⟩ hstep
    exact ⟨.relabelling ⟨[]⟩ next,
      unchanged action ▸ Step.relabel (rename := Relabelling.mk []) hstep,
      Or.inr ⟨next, rfl, rfl⟩⟩

end Cslib.CCS.StaticProcess
