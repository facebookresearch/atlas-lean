/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Relation

/-!
# Soundness of the Owicki–Gries proof method

`Cslib.OwickiGries.AtomicBody` and `Cslib.OwickiGries.AtomicBody.eval` describe loop-free
atomic regions. `Cslib.OwickiGries.Command`, `Cslib.OwickiGries.Command.pre`,
`Cslib.OwickiGries.Command.LocallyCorrect`, `Cslib.OwickiGries.Command.assertions`, and
`Cslib.OwickiGries.Command.atomics` describe annotated component outlines.
`Cslib.OwickiGries.InterferenceFree` expresses preservation of other components' assertions.
`Cslib.OwickiGries.ComponentStep`, `Cslib.OwickiGries.Configuration`,
`Cslib.OwickiGries.ParallelStep`, `Cslib.OwickiGries.initial`, and
`Cslib.OwickiGries.Reachable` give the interleaving semantics.
`Cslib.OwickiGries.Terminated`, `Cslib.OwickiGries.CurrentAssertion`, and
`Cslib.OwickiGries.ParallelValid` express completion, current assertions, and partial correctness.

## Main results

`Cslib.OwickiGries.strongSoundness` proves preservation of current assertions from all entry
preconditions under local correctness and interference freedom. The proof tracks local
correctness and membership in the original outline along continuation stacks, then inducts
on finite computations. Its termination and partial-correctness conclusions follow by
specializing current assertions to empty stacks.

Source: T. Nipkow and L. Prensa Nieto, "Owicki/Gries in Isabelle/HOL", FASE 1999,
LNCS 1577, Sections 4 and 5, Theorems 2 and 3,
https://www21.in.tum.de/~nipkow/pubs/fase99.html.
Original method: S. Owicki and D. Gries, "An axiomatic proof technique for parallel programs I",
Acta Informatica 6(4):319–340, 1976.
-/

@[expose] public section

namespace Cslib.OwickiGries

universe u

/-- Loop-free sequential bodies of atomic regions. -/
inductive AtomicBody (State : Type u) where
  | basic (transform : State → State)
  | seq (first second : AtomicBody State)
  | ite (guard : Set State) (thenBranch elseBranch : AtomicBody State)

/-- Execute a whole atomic body without exposing its intermediate states to the scheduler. -/
noncomputable def AtomicBody.eval {State : Type u} : AtomicBody State → State → State
  | .basic transform, state => transform state
  | .seq first second, state => second.eval (first.eval state)
  | .ite guard thenBranch elseBranch, state =>
      by
        classical
        exact if state ∈ guard then thenBranch.eval state else elseBranch.eval state

/-- Annotated component commands; a sequence inherits its first command's precondition. -/
inductive Command (State : Type u) where
  | basic (pre : Set State) (transform : State → State)
  | seq (first second : Command State)
  | ite (pre guard : Set State) (thenBranch elseBranch : Command State)
  | loop (pre invariant guard : Set State) (body : Command State)
  | await (pre guard : Set State) (body : AtomicBody State)

/-- The assertion at entry to an annotated command. -/
def Command.pre {State : Type u} : Command State → Set State
  | .basic pre _ | .ite pre _ _ _ | .loop pre _ _ _ | .await pre _ _ => pre
  | .seq first _ => first.pre

/-- Hoare-style formation rules for a locally correct proof outline.
Atomic bodies are checked under the annotation intersected with the await guard.
The postcondition parameter permits weakening at every command. -/
def Command.LocallyCorrect {State : Type u} : Command State → Set State → Prop
  | .basic pre transform, post => Set.MapsTo transform pre post
  | .seq first second, post =>
      first.LocallyCorrect second.pre ∧ second.LocallyCorrect post
  | .ite pre guard thenBranch elseBranch, post =>
      pre ∩ guard ⊆ thenBranch.pre ∧ pre \ guard ⊆ elseBranch.pre ∧
        thenBranch.LocallyCorrect post ∧ elseBranch.LocallyCorrect post
  | .loop pre invariant guard body, post =>
      pre ⊆ invariant ∧ invariant ∩ guard ⊆ body.pre ∧
        body.LocallyCorrect invariant ∧ invariant \ guard ⊆ post
  | .await pre guard body, post => Set.MapsTo body.eval (pre ∩ guard) post

/-- All command annotations and loop invariants in a component outline. -/
def Command.assertions {State : Type u} : Command State → List (Set State)
  | .basic pre _ | .await pre _ _ => [pre]
  | .seq first second => first.assertions ++ second.assertions
  | .ite pre _ thenBranch elseBranch =>
      pre :: (thenBranch.assertions ++ elseBranch.assertions)
  | .loop pre invariant _ body => pre :: invariant :: body.assertions

/-- Atomic transformations paired with their effective preconditions.
An await contributes its whole body under `pre ∩ guard`. -/
noncomputable def Command.atomics {State : Type u} :
    Command State → List (Set State × (State → State))
  | .basic pre transform => [(pre, transform)]
  | .seq first second => first.atomics ++ second.atomics
  | .ite _ _ thenBranch elseBranch => thenBranch.atomics ++ elseBranch.atomics
  | .loop _ _ _ body => body.atomics
  | .await pre guard body => [(pre ∩ guard, body.eval)]

/-- Every atomic action of one component, started in a state that satisfies both its own effective
precondition and an assertion of another component's outline (that outline's final postcondition
included), ends in a state satisfying that assertion. -/
def InterferenceFree {State : Type u} {n : Nat}
    (program : Fin n → Command State) (post : Fin n → Set State) : Prop :=
  ∀ i j, i ≠ j → ∀ assertion ∈ post j :: (program j).assertions,
    ∀ action ∈ (program i).atomics, Set.MapsTo action.2 (assertion ∩ action.1) assertion

/-- A component step acts on the head of its continuation stack.
The empty stack is completion. Returning to a loop uses its invariant as the entry assertion. -/
inductive ComponentStep {State : Type u} :
    (List (Command State) × State) → (List (Command State) × State) → Prop where
  | basic (pre : Set State) (transform : State → State)
      (rest : List (Command State)) (state : State) :
      ComponentStep (.basic pre transform :: rest, state) (rest, transform state)
  | seq (first second : Command State) (rest : List (Command State)) (state : State) :
      ComponentStep (.seq first second :: rest, state) (first :: second :: rest, state)
  | iteTrue (pre guard : Set State) (thenBranch elseBranch : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∈ guard) :
      ComponentStep (.ite pre guard thenBranch elseBranch :: rest, state)
        (thenBranch :: rest, state)
  | iteFalse (pre guard : Set State) (thenBranch elseBranch : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∉ guard) :
      ComponentStep (.ite pre guard thenBranch elseBranch :: rest, state)
        (elseBranch :: rest, state)
  | loopTrue (pre invariant guard : Set State) (body : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∈ guard) :
      ComponentStep (.loop pre invariant guard body :: rest, state)
        (body :: .loop invariant invariant guard body :: rest, state)
  | loopFalse (pre invariant guard : Set State) (body : Command State)
      (rest : List (Command State)) (state : State) (hguard : state ∉ guard) :
      ComponentStep (.loop pre invariant guard body :: rest, state) (rest, state)
  | await (pre guard : Set State) (body : AtomicBody State)
      (rest : List (Command State)) (state : State) (hguard : state ∈ guard) :
      ComponentStep (.await pre guard body :: rest, state) (rest, body.eval state)

/-- Shared state and one continuation stack per component. -/
structure Configuration (State : Type u) (n : Nat) where
  state : State
  control : Fin n → List (Command State)

/-- One interleaving step schedules a single unfinished component. -/
inductive ParallelStep {State : Type u} {n : Nat} :
    Configuration State n → Configuration State n → Prop where
  | step (state nextState : State) (control : Fin n → List (Command State))
      (i : Fin n) (nextControl : List (Command State))
      (hstep : ComponentStep (control i, state) (nextControl, nextState)) :
      ParallelStep ⟨state, control⟩ ⟨nextState, Function.update control i nextControl⟩

/-- Each component starts at its given annotated command. -/
def initial {State : Type u} {n : Nat} (program : Fin n → Command State)
    (state : State) : Configuration State n :=
  ⟨state, fun i => [program i]⟩

/-- Finite computation prefixes, including the initial computation point. -/
def Reachable {State : Type u} {n : Nat} (program : Fin n → Command State)
    (state : State) (config : Configuration State n) : Prop :=
  Relation.ReflTransGen ParallelStep (initial program state) config

/-- Completion requires every continuation to be empty; a blocked await is unfinished. -/
def Terminated {State : Type u} {n : Nat} (config : Configuration State n) : Prop :=
  ∀ i, config.control i = []

/-- The assertion at the current computation point of a component. -/
def CurrentAssertion {State : Type u} (post : Set State) : List (Command State) → Set State
  | [] => post
  | command :: _ => command.pre

/-- Partial correctness quantifies over terminating interleaved computations. -/
def ParallelValid {State : Type u} {n : Nat} (pre : Set State)
    (program : Fin n → Command State) (post : Set State) : Prop :=
  ∀ (state : State) (config : Configuration State n),
    state ∈ pre → Reachable program state config → Terminated config → config.state ∈ post

private def StackCorrect {State : Type u} (post : Set State) :
    List (Command State) → Prop
  | [] => True
  | command :: rest =>
      command.LocallyCorrect (CurrentAssertion post rest) ∧ StackCorrect post rest

private def Footprint {State : Type u} (source : Command State)
    (stack : List (Command State)) : Prop :=
  ∀ command ∈ stack,
    (∀ assertion ∈ command.assertions, assertion ∈ source.assertions) ∧
    (∀ action ∈ command.atomics, action ∈ source.atomics)

private theorem pre_mem_assertions {State : Type u} (command : Command State) :
    command.pre ∈ command.assertions := by
  induction command <;> simp_all [Command.pre, Command.assertions]

private theorem step_correct {State : Type u} (post : Set State)
    {stack nextStack : List (Command State)} {state nextState : State}
    (hstep : ComponentStep (stack, state) (nextStack, nextState))
    (hcorrect : StackCorrect post stack) (hstate : state ∈ CurrentAssertion post stack) :
    StackCorrect post nextStack ∧ nextState ∈ CurrentAssertion post nextStack := by
  cases hstep with
  | basic => exact ⟨hcorrect.2, hcorrect.1 hstate⟩
  | seq => exact ⟨⟨hcorrect.1.1, hcorrect.1.2, hcorrect.2⟩, hstate⟩
  | iteTrue _ _ _ _ _ _ hguard =>
      exact ⟨⟨hcorrect.1.2.2.1, hcorrect.2⟩, hcorrect.1.1 ⟨hstate, hguard⟩⟩
  | iteFalse _ _ _ _ _ _ hguard =>
      exact ⟨⟨hcorrect.1.2.2.2, hcorrect.2⟩, hcorrect.1.2.1 ⟨hstate, hguard⟩⟩
  | loopTrue _ _ _ _ _ _ hguard =>
      exact ⟨⟨hcorrect.1.2.2.1,
        ⟨⟨fun _ h => h, hcorrect.1.2⟩, hcorrect.2⟩⟩,
        hcorrect.1.2.1 ⟨hcorrect.1.1 hstate, hguard⟩⟩
  | loopFalse _ _ _ _ _ _ hguard =>
      exact ⟨hcorrect.2, hcorrect.1.2.2.2 ⟨hcorrect.1.1 hstate, hguard⟩⟩
  | await _ _ _ _ _ hguard => exact ⟨hcorrect.2, hcorrect.1 ⟨hstate, hguard⟩⟩

private theorem step_footprint {State : Type u} (source : Command State)
    {stack nextStack : List (Command State)} {state nextState : State}
    (hstep : ComponentStep (stack, state) (nextStack, nextState))
    (hfootprint : Footprint source stack) : Footprint source nextStack := by
  cases hstep with
  | basic =>
      intro command hcommand
      exact hfootprint command (List.mem_cons_of_mem _ hcommand)
  | seq first second rest state =>
      have hhead := hfootprint (.seq first second) (by simp)
      intro command hcommand
      rcases List.mem_cons.mp hcommand with rfl | hcommand
      · exact ⟨fun a ha => hhead.1 a (by simp [Command.assertions, ha]),
          fun a ha => hhead.2 a (by simp [Command.atomics, ha])⟩
      · rcases List.mem_cons.mp hcommand with rfl | hcommand
        · exact ⟨fun a ha => hhead.1 a (by simp [Command.assertions, ha]),
            fun a ha => hhead.2 a (by simp [Command.atomics, ha])⟩
        · exact hfootprint command (List.mem_cons_of_mem _ hcommand)
  | iteTrue pre guard thenBranch elseBranch rest state hguard =>
      have hhead := hfootprint (.ite pre guard thenBranch elseBranch) (by simp)
      intro command hcommand
      rcases List.mem_cons.mp hcommand with rfl | hcommand
      · exact ⟨fun a ha => hhead.1 a (by simp [Command.assertions, ha]),
          fun a ha => hhead.2 a (by simp [Command.atomics, ha])⟩
      · exact hfootprint command (List.mem_cons_of_mem _ hcommand)
  | iteFalse pre guard thenBranch elseBranch rest state hguard =>
      have hhead := hfootprint (.ite pre guard thenBranch elseBranch) (by simp)
      intro command hcommand
      rcases List.mem_cons.mp hcommand with rfl | hcommand
      · exact ⟨fun a ha => hhead.1 a (by simp [Command.assertions, ha]),
          fun a ha => hhead.2 a (by simp [Command.atomics, ha])⟩
      · exact hfootprint command (List.mem_cons_of_mem _ hcommand)
  | loopTrue pre invariant guard body rest state hguard =>
      have hhead := hfootprint (.loop pre invariant guard body) (by simp)
      intro command hcommand
      rcases List.mem_cons.mp hcommand with rfl | hcommand
      · exact ⟨fun a ha => hhead.1 a (by simp [Command.assertions, ha]), hhead.2⟩
      · rcases List.mem_cons.mp hcommand with rfl | hcommand
        · refine ⟨?_, hhead.2⟩
          intro a ha
          simp only [Command.assertions, List.mem_cons] at ha
          exact hhead.1 a (by
            simp only [Command.assertions, List.mem_cons]
            exact ha.elim (fun h => Or.inr (Or.inl h)) Or.inr)
        · exact hfootprint command (List.mem_cons_of_mem _ hcommand)
  | loopFalse =>
      intro command hcommand
      exact hfootprint command (List.mem_cons_of_mem _ hcommand)
  | await =>
      intro command hcommand
      exact hfootprint command (List.mem_cons_of_mem _ hcommand)

private theorem current_mem {State : Type u} (source : Command State) (post : Set State)
    (stack : List (Command State)) (hfootprint : Footprint source stack) :
    CurrentAssertion post stack ∈ post :: source.assertions := by
  cases stack with
  | nil => simp [CurrentAssertion]
  | cons command rest =>
      exact List.mem_cons_of_mem _ ((hfootprint command (by simp)).1 _
        (pre_mem_assertions command))

private theorem step_preserves {State : Type u} (source : Command State)
    (post assertion : Set State)
    {stack nextStack : List (Command State)} {state nextState : State}
    (hstep : ComponentStep (stack, state) (nextStack, nextState))
    (hfootprint : Footprint source stack) (hstate : state ∈ CurrentAssertion post stack)
    (hassertion : state ∈ assertion)
    (hstable : ∀ action ∈ source.atomics,
      Set.MapsTo action.2 (assertion ∩ action.1) assertion) :
    nextState ∈ assertion := by
  cases hstep with
  | basic pre transform rest state =>
      exact hstable (pre, transform)
        ((hfootprint (.basic pre transform) (by simp)).2 _
          (by simp [Command.atomics])) ⟨hassertion, hstate⟩
  | await pre guard body rest state hguard =>
      exact hstable (pre ∩ guard, body.eval)
        ((hfootprint (.await pre guard body) (by simp)).2 _
          (by simp [Command.atomics])) ⟨hassertion, hstate, hguard⟩
  | seq => exact hassertion
  | iteTrue => exact hassertion
  | iteFalse => exact hassertion
  | loopTrue => exact hassertion
  | loopFalse => exact hassertion

private def ConfigurationCorrect {State : Type u} {n : Nat}
    (program : Fin n → Command State) (post : Fin n → Set State)
    (config : Configuration State n) : Prop :=
  ∀ i, StackCorrect (post i) (config.control i) ∧
    Footprint (program i) (config.control i) ∧
    config.state ∈ CurrentAssertion (post i) (config.control i)

private theorem parallel_preserves {State : Type u} {n : Nat}
    (program : Fin n → Command State) (post : Fin n → Set State)
    (hinterference : InterferenceFree program post)
    {config nextConfig : Configuration State n} (hstep : ParallelStep config nextConfig)
    (hcorrect : ConfigurationCorrect program post config) :
    ConfigurationCorrect program post nextConfig := by
  cases hstep with
  | step state nextState control i nextControl hstep =>
      intro j
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using
          And.intro (step_correct (post i) hstep (hcorrect i).1 (hcorrect i).2.2).1
            (And.intro (step_footprint (program i) hstep (hcorrect i).2.1)
              (step_correct (post i) hstep (hcorrect i).1 (hcorrect i).2.2).2)
      · simpa only [Function.update_of_ne hji] using
          And.intro (hcorrect j).1 (And.intro (hcorrect j).2.1
            (step_preserves (program i) (post i)
              (CurrentAssertion (post j) (control j)) hstep (hcorrect i).2.1
              (hcorrect i).2.2 (hcorrect j).2.2
              (hinterference i j (Ne.symm hji) _
                (current_mem (program j) (post j) (control j) (hcorrect j).2.1))))

private theorem reachable_correct {State : Type u} {n : Nat}
    (program : Fin n → Command State) (post : Fin n → Set State)
    (hlocal : ∀ i, (program i).LocallyCorrect (post i))
    (hinterference : InterferenceFree program post)
    (state : State) (config : Configuration State n)
    (hpre : ∀ i, state ∈ (program i).pre) (hreach : Reachable program state config) :
    ConfigurationCorrect program post config := by
  induction hreach with
  | refl =>
      intro i
      refine ⟨⟨hlocal i, trivial⟩, ?_, hpre i⟩
      intro command hcommand
      have heq : command = program i := List.mem_singleton.mp hcommand
      subst command
      exact ⟨fun _ h => h, fun _ h => h⟩
  | tail _ hstep ih => exact parallel_preserves program post hinterference hstep ih

/-- **Strong soundness of the Owicki–Gries proof method.** For any finite family of annotated
component commands over an arbitrary state type, local correctness and interference freedom
ensure that every computation point reachable from the intersection of entry preconditions
satisfies each unfinished component's current precondition and each finished component's
postcondition. Consequently, every terminating computation satisfies all postconditions
simultaneously, giving the parallel partial-correctness Hoare triple. No termination or
scheduler fairness assumption is required.

Source: T. Nipkow and L. Prensa Nieto, "Owicki/Gries in Isabelle/HOL", FASE 1999,
LNCS 1577, Sections 4 and 5, Theorems 2 and 3,
https://www21.in.tum.de/~nipkow/pubs/fase99.html.
Original method: S. Owicki and D. Gries, "An axiomatic proof technique for parallel programs I",
Acta Informatica 6(4):319–340, 1976. -/
public theorem strongSoundness {State : Type u} {n : Nat}
    (program : Fin n → Command State) (post : Fin n → Set State)
    (hlocal : ∀ i, (program i).LocallyCorrect (post i))
    (hinterference : InterferenceFree program post) :
    (∀ (state : State) (config : Configuration State n),
      (∀ i, state ∈ (program i).pre) → Reachable program state config →
        ∀ i, config.state ∈ CurrentAssertion (post i) (config.control i)) ∧
    (∀ (state : State) (config : Configuration State n),
      (∀ i, state ∈ (program i).pre) → Reachable program state config →
        Terminated config → ∀ i, config.state ∈ post i) ∧
    ParallelValid {state | ∀ i, state ∈ (program i).pre} program
      {state | ∀ i, state ∈ post i}
    := by
  have hcurrent : ∀ (state : State) (config : Configuration State n),
      (∀ i, state ∈ (program i).pre) → Reachable program state config →
        ∀ i, config.state ∈ CurrentAssertion (post i) (config.control i) := by
    intro state config hpre hreach i
    exact (reachable_correct program post hlocal hinterference state config hpre hreach i).2.2
  have hterminated : ∀ (state : State) (config : Configuration State n),
      (∀ i, state ∈ (program i).pre) → Reachable program state config →
        Terminated config → ∀ i, config.state ∈ post i := by
    intro state config hpre hreach hdone i
    simpa only [hdone i, CurrentAssertion] using hcurrent state config hpre hreach i
  exact ⟨hcurrent, hterminated, hterminated⟩

end Cslib.OwickiGries
