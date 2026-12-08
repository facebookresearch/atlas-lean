/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Basic
public import Mathlib.Logic.Relation

/-!
# Rely-guarantee commands and their small-step semantics

Commands with state transformers and set-valued guards, sequential and parallel configurations,
the least program transition relation (with atomic await), its finite executions and the
parallel step, after Prensa Nieto's HOL-Hoare_Parallel.
-/

namespace Cslib.Languages.RelyGuarantee

@[expose] public section

universe u

/-- **Rely-guarantee command.** Commands with state transformers and set-valued guards. -/
inductive Command (State : Type*) where
  | basic (f : State → State)
  | seq (first second : Command State)
  | cond (guard : Set State) (yes no : Command State)
  | whileDo (guard : Set State) (body : Command State)
  | await (guard : Set State) (body : Command State)

/-- **Sequential configuration of a rely-guarantee program.** Sequential configurations; `none`
denotes termination. -/
abbrev Config (State : Type*) := Option (Command State) × State

mutual

/-- **Program step of a rely-guarantee command.** The least program transition relation, including
atomic, interference-free await. -/
inductive ProgramStep {State : Type u} : Config State → Config State → Prop where
  | basic (f : State → State) (s : State) :
      ProgramStep (some (.basic f), s) (none, f s)
  | seqDone {first second : Command State} {s t : State} :
      ProgramStep (some first, s) (none, t) →
      ProgramStep (some (.seq first second), s) (some second, t)
  | seqStep {first second residual : Command State} {s t : State} :
      ProgramStep (some first, s) (some residual, t) →
      ProgramStep (some (.seq first second), s) (some (.seq residual second), t)
  | condTrue {guard : Set State} {yes no : Command State} {s : State} :
      s ∈ guard → ProgramStep (some (.cond guard yes no), s) (some yes, s)
  | condFalse {guard : Set State} {yes no : Command State} {s : State} :
      s ∉ guard → ProgramStep (some (.cond guard yes no), s) (some no, s)
  | whileFalse {guard : Set State} {body : Command State} {s : State} :
      s ∉ guard → ProgramStep (some (.whileDo guard body), s) (none, s)
  | whileTrue {guard : Set State} {body : Command State} {s : State} :
      s ∈ guard → ProgramStep (some (.whileDo guard body), s)
        (some (.seq body (.whileDo guard body)), s)
  | await {guard : Set State} {body : Command State} {s t : State} :
      s ∈ guard → ProgramSteps (some body, s) (none, t) →
      ProgramStep (some (.await guard body), s) (none, t)

/-- **Finite program-only executions of a rely-guarantee command.** Program-only finite execution:
finite sequences of program steps. -/
inductive ProgramSteps {State : Type u} : Config State → Config State → Prop where
  | refl (a : Config State) : ProgramSteps a a
  | tail {a b c : Config State} :
      ProgramSteps a b → ProgramStep b c → ProgramSteps a c

end

/-- **Program-only executions are the reflexive-transitive closure of program steps.** The mutual
execution relation is exactly the usual reflexive-transitive closure. -/
theorem programSteps_iff {State : Type*} {a b : Config State} :
    ProgramSteps a b ↔ Relation.ReflTransGen ProgramStep a b := by
  constructor
  · intro h
    refine ProgramSteps.rec (motive_1 := fun _ _ _ => True)
      (motive_2 := fun a b _ => Relation.ReflTransGen ProgramStep a b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    all_goals try (intros; trivial)
    intro a b c _ step ih _
    exact ih.tail step
  · intro h
    induction h with
    | refl => exact .refl _
    | tail h step ih => exact .tail ih step

/-- **Parallel configuration of rely-guarantee programs.** Parallel configurations share one state
among a list of optional commands. -/
abbrev ParallelConfig (State : Type*) := List (Option (Command State)) × State

/-- **Rely-guarantee parallel step.** One component steps; the prefix and suffix of the command list
are preserved. -/
def parallelStep {State : Type*} (a b : ParallelConfig State) : Prop :=
  ∃ (front back : List (Option (Command State))) (P Q : Option (Command State)),
    a.1 = front ++ P :: back ∧ b.1 = front ++ Q :: back ∧
      ProgramStep (P, a.2) (Q, b.2)

end

end Cslib.Languages.RelyGuarantee
