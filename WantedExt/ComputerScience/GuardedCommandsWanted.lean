/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Relation

/-!
# Guarded-command syntax and operational semantics
-/

@[expose] public section

namespace Cslib.Languages.GuardedCommands

/-- An arm `B → SL`, with a guard and a nonempty ordered body. -/
structure Arm (Guard : Type*) (Statement : Type*) where
  guard : Guard
  head : Statement
  tail : List Statement

/-- Statements: basic statements, alternatives `if … fi` and repetitions `do … od`, each construct
with a nonempty list of arms given as a first arm and the rest. -/
inductive Stmt (Basic : Type*) (Guard : Type*) where
  | basic (stmt : Basic)
  | alternative (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard)))
  | repetition (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard)))

/-- Configurations: `run pending state` (the statements still to execute, in list order, from
`state`), `done state` (normal termination in `state`), or `abort`. -/
inductive Config (Basic : Type*) (Guard : Type*) (State : Type*) where
  | run (pending : List (Stmt Basic Guard)) (state : State)
  | done (state : State)
  | abort

/-- Operational semantics of guarded commands: a selection relation `select arms state arm` that
holds exactly when `arm` is one of `arms` with a true guard in `state` (so it depends only on which
arms occur), and a step relation on configurations in which a finished run moves to `done`, a basic
statement steps by `execBasic`, an alternative aborts when every guard is false and otherwise runs
a selected body, a repetition exits when every guard is false and otherwise runs a selected body
and then repeats, `done` and `abort` have no steps, and a repetition that terminates properly ends
in a state where every guard is false. -/
structure Semantics (Basic : Type*) (Guard : Type*) (State : Type*)
    (eval : Guard → State → Bool) (execBasic : Basic → State → State → Prop) where
  select : List (Arm Guard (Stmt Basic Guard)) → State → Arm Guard (Stmt Basic Guard) → Prop
  select_iff : ∀ (arms : List (Arm Guard (Stmt Basic Guard))) (state : State)
      (arm : Arm Guard (Stmt Basic Guard)),
    select arms state arm ↔ arm ∈ arms ∧ eval arm.guard state = true
  select_order : ∀ (arms arms' : List (Arm Guard (Stmt Basic Guard))) (state : State)
      (arm : Arm Guard (Stmt Basic Guard)),
    (∀ a : Arm Guard (Stmt Basic Guard), a ∈ arms ↔ a ∈ arms') →
      (select arms state arm ↔ select arms' state arm)
  step : Config Basic Guard State → Config Basic Guard State → Prop
  finish_iff : ∀ (state : State) (target : Config Basic Guard State),
    step (.run [] state) target ↔ target = .done state
  basic_iff : ∀ (stmt : Basic) (pending : List (Stmt Basic Guard)) (state : State)
      (target : Config Basic Guard State),
    step (.run (.basic stmt :: pending) state) target ↔
      ∃ next : State, execBasic stmt state next ∧ target = .run pending next
  alternative_iff : ∀ (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard))) (pending : List (Stmt Basic Guard))
      (state : State) (target : Config Basic Guard State),
    step (.run (.alternative first rest :: pending) state) target ↔
      (target = .abort ∧
        ∀ arm : Arm Guard (Stmt Basic Guard), arm ∈ first :: rest →
          eval arm.guard state = false) ∨
      ∃ arm : Arm Guard (Stmt Basic Guard), select (first :: rest) state arm ∧
        target = .run (arm.head :: (arm.tail ++ pending)) state
  repetition_iff : ∀ (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard))) (pending : List (Stmt Basic Guard))
      (state : State) (target : Config Basic Guard State),
    step (.run (.repetition first rest :: pending) state) target ↔
      (target = .run pending state ∧
        ∀ arm : Arm Guard (Stmt Basic Guard), arm ∈ first :: rest →
          eval arm.guard state = false) ∨
      ∃ arm : Arm Guard (Stmt Basic Guard), select (first :: rest) state arm ∧
        target = .run (arm.head :: (arm.tail ++ (.repetition first rest :: pending))) state
  done_terminal : ∀ (state : State) (target : Config Basic Guard State),
    ¬ step (.done state) target
  abort_terminal : ∀ target : Config Basic Guard State, ¬ step .abort target
  proper_repetition_termination : ∀ (first : Arm Guard (Stmt Basic Guard))
      (rest : List (Arm Guard (Stmt Basic Guard))) (initial final : State),
    Relation.ReflTransGen step (.run [.repetition first rest] initial) (.done final) →
      ∀ arm : Arm Guard (Stmt Basic Guard), arm ∈ first :: rest → eval arm.guard final = false

/-- **Guarded commands.** For supplied basic statements, states, Boolean expressions and their
state-dependent evaluation, construct the operational semantics of Dijkstra's guarded-command
language. `execBasic` supplies the successful state transitions of basic statements.

Each guarded command has a nonempty ordered body, and each alternative or repetition has a
nonempty finite collection of commands. Selection permits every member whose guard is true,
independently of the order or multiplicity of the commands. The disjunction `BB` of their guards
holds exactly when some command is selectable. Selected bodies execute from left to right.
An alternative aborts when all guards are false, and otherwise executes any selected body.
A repetition exits normally when all guards are false, and otherwise executes any selected body
before repeating and reevaluating the guards. Every properly terminating repetition has all
its guards false in its final state; termination is not required for every execution.

Source: E. W. Dijkstra, “Guarded commands, nondeterminacy and formal derivation of programs”,
*Communications of the ACM* 18(8), 453–457 (1975), Section 2; author's manuscript
[EWD472, Section 2](https://www.cs.utexas.edu/~EWD/ewd04xx/EWD472.PDF). -/
def_wanted guardedCommands (Basic : Type*) (Guard : Type*) (State : Type*)
    (eval : Guard → State → Bool) (execBasic : Basic → State → State → Prop) :
    Semantics Basic Guard State eval execBasic

end Cslib.Languages.GuardedCommands
