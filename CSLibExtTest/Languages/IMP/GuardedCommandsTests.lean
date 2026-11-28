/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.BigStep
import CSLibExt.Languages.IMP.GuardedCommands
import Mathlib.Logic.Relation

namespace Cslib.IMP.Guarded.Tests

local notation "ImpStep" => Step BigStep
local notation "ImpSteps" => Relation.ReflTransGen ImpStep

private def zero : State := fun _ => 0

private def disabled : Arm Cmd := (.truth false, .basic .skip, [])

-- The same false guard aborts an alternative but lets a repetition continue in the same state.
example (next : Config Cmd) :
    ImpStep (.run [.alternative disabled [], .basic .skip] zero) next ↔ next = .abort := by
  constructor
  · intro step
    cases step with
    | alternativeChoose member enabled =>
      cases List.mem_singleton.mp member
      simp at enabled
    | alternativeAbort => rfl
  · rintro rfl
    exact .alternativeAbort (by simp [disabled])

example (next : Config Cmd) :
    ImpStep (.run [.repetition disabled [], .basic .skip] zero) next ↔
      next = .run [.basic .skip] zero := by
  constructor
  · intro step
    cases step with
    | repetitionChoose member enabled =>
      cases List.mem_singleton.mp member
      simp at enabled
    | repetitionExit => rfl
  · rintro rfl
    exact .repetitionExit (by simp [disabled])

example (next : Config Cmd) : ¬ ImpStep .abort next := by
  intro step
  cases step

example (next : Config Cmd) : ¬ ImpStep (.done zero) next := by
  intro step
  cases step

-- An unspecified basic transition is stuck, not an abort or a successful result.
example (next : Config Unit) : ¬ Step (fun _ _ _ => False) (.run [.basic ()] zero) next := by
  intro step
  cases step with
  | basic exec => exact exec

private def put (n : Nat) : Stmt Cmd := .basic (.assign 0 (.const n))

private def one : Arm Cmd := (.truth true, put 1, [])
private def two : Arm Cmd := (.truth true, put 2, [])

-- A false first guard does not prevent either later arm from running. Reordering the later arms
-- and repeating one of them gives the same two next configurations and no abort.
private theorem alternative_results (rest : List (Arm Cmd))
    (members : ∀ arm, arm ∈ rest ↔ arm = one ∨ arm = two) (next : Config Cmd) :
    ImpStep (.run [.alternative disabled rest] zero) next ↔
      next = .run [put 1] zero ∨ next = .run [put 2] zero := by
  have oneMember : one ∈ disabled :: rest := List.mem_cons_of_mem _ ((members one).2 (.inl rfl))
  have twoMember : two ∈ disabled :: rest := List.mem_cons_of_mem _ ((members two).2 (.inr rfl))
  constructor
  · intro step
    cases step with
    | alternativeChoose member enabled =>
      rcases List.mem_cons.mp member with h | h
      · cases h
        simp at enabled
      · rcases (members _).mp h with h | h
        · cases h
          exact Or.inl rfl
        · cases h
          exact Or.inr rfl
    | alternativeAbort allFalse =>
      have disabledOne := allFalse one oneMember
      simp [one] at disabledOne
  · rintro (rfl | rfl)
    · exact .alternativeChoose (guard := .truth true) (head := put 1) (tail := []) oneMember
        (BExp.eval_truth true zero)
    · exact .alternativeChoose (guard := .truth true) (head := put 2) (tail := []) twoMember
        (BExp.eval_truth true zero)

example (next : Config Cmd) :
    (ImpStep (.run [.alternative disabled [one, two]] zero) next ↔
      next = .run [put 1] zero ∨ next = .run [put 2] zero) ∧
    (ImpStep (.run [.alternative disabled [two, one, two]] zero) next ↔
      next = .run [put 1] zero ∨ next = .run [put 2] zero) := by
  refine ⟨alternative_results _ ?_ _, alternative_results _ ?_ _⟩
  · simp
  · simp [or_left_comm]

example (n : Nat) (h : n = 1 ∨ n = 2) :
    ImpSteps (.run [.alternative disabled [one, two]] zero) (.done (Function.update zero 0 n)) := by
  have choose := alternative_results [one, two] (by simp) (.run [put n] zero)
  have assign : BigStep (.assign 0 (.const n)) zero (Function.update zero 0 n) :=
    BigStep.assign_iff.mpr (by rw [AExp.eval_const])
  refine .head (choose.mpr ?_) (.head (Step.basic assign) (.single (.finish _)))
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

example :
    ImpStep (.run [.repetition disabled [one, two]] zero)
      (.run [put 1, .repetition disabled [one, two]] zero) ∧
    ImpStep (.run [.repetition disabled [one, two]] zero)
      (.run [put 2, .repetition disabled [one, two]] zero) := by
  constructor
  · exact .repetitionChoose (guard := .truth true) (head := put 1) (tail := [])
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (BExp.eval_truth true zero)
  · exact .repetitionChoose (guard := .truth true) (head := put 2) (tail := [])
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      (BExp.eval_truth true zero)

private def maxLeft : Arm Cmd := (.le (.var 1) (.var 0), .basic (.assign 2 (.var 0)), [])
private def maxRight : Arm Cmd := (.le (.var 0) (.var 1), .basic (.assign 2 (.var 1)), [])

-- The enabled assignments in Dijkstra's maximum example are checked directly with IMP semantics.
example (s : State) :
    (maxLeft.1.eval s = true ∨ maxRight.1.eval s = true) ∧
    (maxLeft.1.eval s = true → ∀ final, BigStep (.assign 2 (.var 0)) s final →
      final 2 = max (s 0) (s 1)) ∧
    (maxRight.1.eval s = true → ∀ final, BigStep (.assign 2 (.var 1)) s final →
      final 2 = max (s 0) (s 1)) := by
  simp only [maxLeft, maxRight, BExp.eval_le_eq_true, AExp.eval_var, BigStep.assign_iff]
  refine ⟨Nat.le_total _ _, ?_, ?_⟩
  · rintro h _ rfl
    simp [Nat.max_eq_left h]
  · rintro h _ rfl
    simp [Nat.max_eq_right h]

-- Client: at a tie, the second arm can run even though the first arm is also enabled.
example :
    ImpSteps (.run [.alternative maxLeft [maxRight]] zero) (.done (Function.update zero 2 0)) := by
  have enabled : maxRight.1.eval zero = true := by simp [maxRight, zero]
  have assign : BigStep (.assign 2 (.var 1)) zero (Function.update zero 2 0) :=
    BigStep.assign_iff.mpr (by simp [zero])
  refine .head (Step.alternativeChoose (guard := maxRight.1) (head := maxRight.2.1)
    (tail := maxRight.2.2) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) enabled) ?_
  exact .head (Step.basic assign) (.single (.finish _))

private def positive : BExp := .le (.const 1) (.var 0)
private def snapshot : Cmd := .assign 1 (.var 0)
private def decrement : Cmd := .assign 0 (.sub (.var 0) (.const 1))
private def countdownArm : Arm Cmd := (positive, .basic snapshot, [.basic decrement])
private def countdown : Stmt Cmd := .repetition countdownArm []

-- An enabled repetition cannot exit early. Its body precedes the rescheduled repetition.
example (next : Config Cmd) :
    ImpStep (.run [countdown] (Function.update zero 0 2)) next ↔
      next = .run [.basic snapshot, .basic decrement, countdown] (Function.update zero 0 2) := by
  have enabled : positive.eval (Function.update zero 0 2) = true := by simp [positive]
  constructor
  · intro step
    cases step with
    | repetitionChoose member _ =>
      cases List.mem_singleton.mp member
      rfl
    | repetitionExit allFalse =>
      have disabledGuard := allFalse countdownArm (List.mem_singleton_self _)
      exact (Bool.eq_false_iff.mp disabledGuard enabled).elim
  · rintro rfl
    exact .repetitionChoose (guard := positive) (head := .basic snapshot) (tail := [.basic decrement])
      (List.mem_singleton_self _) enabled

private theorem countdown_iteration (s : State) (enabled : positive.eval s = true) :
    ImpSteps (.run [countdown] s)
      (.run [countdown] (Function.update (Function.update s 1 (s 0)) 0 (s 0 - 1))) := by
  let middle := Function.update s 1 (s 0)
  have takeSnapshot : BigStep snapshot s middle :=
    BigStep.assign_iff.mpr (by simp [middle])
  have takeDecrement : BigStep decrement middle (Function.update middle 0 (s 0 - 1)) :=
    BigStep.assign_iff.mpr (by simp [middle])
  refine .head (Step.repetitionChoose (first := countdownArm) (guard := positive)
    (head := .basic snapshot) (tail := [.basic decrement]) (List.mem_singleton_self _) enabled) ?_
  exact .head (Step.basic takeSnapshot) (.single (Step.basic takeDecrement))

-- Two iterations: the loop tests the guard again after both assignments, and the final
-- snapshot is 1 rather than 0 because taking it precedes the decrement.
example : ∃ final, ImpSteps (.run [countdown] (Function.update zero 0 2)) (.done final) ∧
    final 0 = 0 ∧ final 1 = 1 := by
  let s0 := Function.update zero 0 2
  let s1 := Function.update (Function.update s0 1 2) 0 1
  let s2 := Function.update (Function.update s1 1 1) 0 0
  refine ⟨s2, ?_, by simp [s2], by simp [s2]⟩
  have first : ImpSteps (.run [countdown] s0) (.run [countdown] s1) :=
    countdown_iteration s0 (by simp [positive, s0])
  have second : ImpSteps (.run [countdown] s1) (.run [countdown] s2) :=
    countdown_iteration s1 (by simp [positive, s1])
  have exit : ImpStep (.run [countdown] s2) (.run [] s2) := by
    apply Step.repetitionExit
    simp only [List.mem_singleton]
    rintro _ rfl
    simp [countdownArm, positive, Bool.eq_false_iff, s2]
  exact ((first.trans second).tail exit).tail (.finish s2)

#print axioms Cslib.IMP.Guarded.Stmt
#print axioms Cslib.IMP.Guarded.Arm
#print axioms Cslib.IMP.Guarded.Config
#print axioms Cslib.IMP.Guarded.Step

end Cslib.IMP.Guarded.Tests
