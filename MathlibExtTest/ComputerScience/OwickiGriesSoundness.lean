/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.OwickiGriesSoundness
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for soundness of the Owicki–Gries proof method

Concrete applications of `Cslib.OwickiGries.strongSoundness` use two components updating
independent natural-number fields. The first chooses a branch and increments through a loop;
the second increments twice in one guarded atomic body. Tests derive current assertions,
terminating postconditions, and partial correctness, and exhibit computations through both
conditional branches, loop continuation and exit, and an await after its peer has finished.

Source: T. Nipkow and L. Prensa Nieto, "Owicki/Gries in Isabelle/HOL", FASE 1999,
LNCS 1577, Sections 4 and 5, Theorems 2 and 3,
https://www21.in.tum.de/~nipkow/pubs/fase99.html.
Original method: S. Owicki and D. Gries, "An axiomatic proof technique for parallel programs I",
Acta Informatica 6(4):319–340, 1976.
-/

namespace MathlibExtTest.ComputerScience.OwickiGriesSoundness

open Cslib.OwickiGries

private abbrev State := Nat × Nat

private def left (value : Nat) : Set State := {state | state.1 = value}

private def right (value : Nat) : Set State := {state | state.2 = value}

private def entry : Set State := {state | state.1 = 0 ∨ state.1 = 1}

private def invariant : Set State := {state | state.1 = 1 ∨ state.1 = 2}

private def incrementLeft (state : State) : State := (state.1 + 1, state.2)

private def incrementRight (state : State) : State := (state.1, state.2 + 1)

private def choice : Command State :=
  .ite entry (left 0) (.basic (left 0) incrementLeft) (.basic (left 1) id)

private def repetition : Command State :=
  .loop (left 1) invariant (left 1) (.basic (left 1) incrementLeft)

private def atomic : AtomicBody State :=
  .seq (.basic incrementRight)
    (.ite (right 1) (.basic incrementRight) (.basic (fun state => (state.1, state.2 + 3))))

private def program (i : Fin 2) : Command State :=
  if i = 0 then .seq choice repetition else .await (right 0) (right 0) atomic

private def post (i : Fin 2) : Set State := if i = 0 then left 2 else right 2

private theorem local_correct : ∀ i, (program i).LocallyCorrect (post i) := by
  intro i
  fin_cases i <;>
    simp [program, post, choice, repetition, atomic, Command.LocallyCorrect, Command.pre,
      Set.MapsTo, Set.subset_def, AtomicBody.eval, left, right, entry, invariant,
      incrementLeft, incrementRight]

private theorem interference_free : InterferenceFree program post := by
  intro i j hne assertion hassertion action haction state hstate
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · simp only [post, Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff, zero_add,
      Nat.succ_ne_self, ↓reduceIte, program, Command.assertions, List.mem_cons,
      List.not_mem_nil, or_false, Fin.zero_eta, choice, repetition, Command.atomics,
      List.cons_append, List.nil_append] at hassertion haction
    rcases hassertion with rfl | rfl <;>
      rcases haction with rfl | rfl | rfl <;> exact hstate.1
  · simp only [post, Fin.zero_eta, Fin.isValue, ↓reduceIte, program, choice, repetition,
      Command.assertions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, or_self_left, Fin.mk_one, Fin.one_eq_zero_iff, zero_add, Nat.succ_ne_self,
      Command.atomics, Std.le_refl, inf_of_le_left] at hassertion haction
    subst action
    have hy : state.2 = 0 := hstate.2
    rcases hassertion with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [atomic, AtomicBody.eval, incrementRight, left, right, entry, invariant, hy]
        using hstate.1
  · exact (hne rfl).elim

example (config : Configuration State 2) (hreach : Reachable program (0, 0) config) :
    ∀ i, config.state ∈ CurrentAssertion (post i) (config.control i) := by
  apply (strongSoundness program post local_correct interference_free).1 (0, 0) config
  · intro i
    fin_cases i <;> simp [program, choice, Command.pre, entry, right]
  · exact hreach

example (config : Configuration State 2) (hreach : Reachable program (1, 0) config)
    (hdone : Terminated config) : config.state = (2, 2) := by
  have hpost := (strongSoundness program post local_correct interference_free).2.1
    (1, 0) config (by intro i; fin_cases i <;>
      simp [program, choice, Command.pre, entry, right]) hreach hdone
  exact Prod.ext (hpost 0) (hpost 1)

example : ParallelValid {state | (state.1 = 0 ∨ state.1 = 1) ∧ state.2 = 0}
    program {state | state = (2, 2)} := by
  intro state config hpre hreach hdone
  have hpost := (strongSoundness program post local_correct interference_free).2.2
    state config (by
      intro i
      fin_cases i
      · exact hpre.1
      · exact hpre.2)
    hreach hdone
  exact Prod.ext (hpost 0) (hpost 1)

private def point (state : State) (stack : List (Command State))
    (pending : Bool := true) : Configuration State 2 :=
  ⟨state, fun i => if i = 0 then stack else if pending then [program 1] else []⟩

private theorem schedule_left (state nextState : State)
    (stack nextStack : List (Command State))
    (hstep : ComponentStep (stack, state) (nextStack, nextState)) :
    ParallelStep (point state stack) (point nextState nextStack) := by
  have hupdate : Function.update (point state stack).control 0 nextStack =
      (point nextState nextStack).control := by
    funext i
    fin_cases i <;> simp [point, Function.update]
  change ParallelStep ⟨state, (point state stack).control⟩
    ⟨nextState, (point nextState nextStack).control⟩
  rw [← hupdate]
  exact ParallelStep.step state nextState (point state stack).control 0 nextStack
    (by simpa [point] using hstep)

private theorem left_finishes (start : State) (hentry : start.1 = 0 ∨ start.1 = 1)
    (hzero : start.2 = 0) : Reachable program start (point (2, 0) []) := by
  have hstart : initial program start = point start [.seq choice repetition] := by
    dsimp only [initial, point]
    congr 1
    funext i
    fin_cases i <;> simp [program]
  change Relation.ReflTransGen ParallelStep (initial program start) _
  rw [hstart]
  have hseq := schedule_left start start [.seq choice repetition] [choice, repetition]
    (ComponentStep.seq choice repetition [] start)
  have hchoose : Relation.ReflTransGen ParallelStep (point start [choice, repetition])
      (point (1, 0) [repetition]) := by
    rcases hentry with hx | hx
    · have hs : start = (0, 0) := Prod.ext hx hzero
      subst start
      exact (Relation.ReflTransGen.single (schedule_left _ _ _ _
        (ComponentStep.iteTrue entry (left 0) _ _ [repetition] (0, 0) rfl))).tail
        (schedule_left _ _ _ _ (ComponentStep.basic (left 0) incrementLeft [repetition] (0, 0)))
    · have hs : start = (1, 0) := Prod.ext hx hzero
      subst start
      exact (Relation.ReflTransGen.single (schedule_left _ _ _ _
        (ComponentStep.iteFalse entry (left 0) _ _ [repetition] (1, 0) (by simp [left])))).tail
        (schedule_left _ _ _ _ (ComponentStep.basic (left 1) id [repetition] (1, 0)))
  have hloop := schedule_left (1, 0) (1, 0) [repetition]
    [.basic (left 1) incrementLeft,
      .loop invariant invariant (left 1) (.basic (left 1) incrementLeft)]
    (ComponentStep.loopTrue (left 1) invariant (left 1) _ [] (1, 0) rfl)
  have hbody := schedule_left (1, 0) (2, 0)
    [.basic (left 1) incrementLeft,
      .loop invariant invariant (left 1) (.basic (left 1) incrementLeft)]
    [.loop invariant invariant (left 1) (.basic (left 1) incrementLeft)]
    (ComponentStep.basic (left 1) incrementLeft _ (1, 0))
  have hexit := schedule_left (2, 0) (2, 0)
    [.loop invariant invariant (left 1) (.basic (left 1) incrementLeft)] []
    (ComponentStep.loopFalse invariant invariant (left 1) _ [] (2, 0) (by simp [left]))
  exact (((Relation.ReflTransGen.single hseq).trans hchoose).tail hloop).tail hbody |>.tail hexit

example : (point (2, 0) []).state ∈ post 0 ∧
    (point (2, 0) []).state ∈ CurrentAssertion (post 1) ((point (2, 0) []).control 1) := by
  have h := (strongSoundness program post local_correct interference_free).1 (0, 0)
    (point (2, 0) []) (by intro i; fin_cases i <;>
      simp [program, choice, Command.pre, entry, right]) (left_finishes (0, 0) (Or.inl rfl) rfl)
  exact ⟨h 0, h 1⟩

private theorem await_finishes : ParallelStep (point (2, 0) []) (point (2, 2) [] false) := by
  have hstep : ComponentStep ((point (2, 0) []).control 1, (2, 0)) ([], (2, 2)) := by
    simpa [point, program, atomic, AtomicBody.eval, incrementRight, right] using
      ComponentStep.await (right 0) (right 0) atomic [] (2, 0) rfl
  have hupdate : Function.update (point (2, 0) []).control 1 [] =
      (point (2, 2) [] false).control := by
    funext i
    fin_cases i <;> simp [point, Function.update]
  change ParallelStep ⟨(2, 0), (point (2, 0) []).control⟩
    ⟨(2, 2), (point (2, 2) [] false).control⟩
  rw [← hupdate]
  exact ParallelStep.step (2, 0) (2, 2) (point (2, 0) []).control 1 [] hstep

example : (point (2, 2) [] false).state ∈ post 0 ∧
    (point (2, 2) [] false).state ∈ post 1 := by
  have hreach := (left_finishes (1, 0) (Or.inr rfl) rfl).tail await_finishes
  have h := (strongSoundness program post local_correct interference_free).2.1 (1, 0)
    (point (2, 2) [] false) (by intro i; fin_cases i <;>
      simp [program, choice, Command.pre, entry, right]) hreach
    (by intro i; fin_cases i <;> simp [point])
  exact ⟨h 0, h 1⟩

end MathlibExtTest.ComputerScience.OwickiGriesSoundness
