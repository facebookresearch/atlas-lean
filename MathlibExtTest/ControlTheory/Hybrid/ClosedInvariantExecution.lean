/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.ClosedInvariantExecution
import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Linter.Style -- shake: keep

/-!
# Tests for closed-invariant hybrid automata

Two parallel edges have the same locations but different resets. The tests use the
public transition constructors, endpoint laws and reachability theorem.
-/

namespace ControlTheory.Hybrid

open scoped NNReal

private abbrev Point := EuclideanSpace ℝ (Fin 1)
private noncomputable def onePoint : Point := EuclideanSpace.single 0 1
private noncomputable def twoPoint : Point := EuclideanSpace.single 0 2

private theorem onePoint_ne_zero : onePoint ≠ 0 := by
  intro h
  have h₀ := congrArg (fun x : Point ↦ x 0) h
  norm_num [onePoint, PiLp.single_apply] at h₀

private theorem twoPoint_ne_zero : twoPoint ≠ 0 := by
  intro h
  have h₀ := congrArg (fun x : Point ↦ x 0) h
  norm_num [twoPoint, PiLp.single_apply] at h₀

private theorem twoPoint_ne_onePoint : twoPoint ≠ onePoint := by
  intro h
  have h₀ := congrArg (fun x : Point ↦ x 0) h
  norm_num [onePoint, twoPoint, PiLp.single_apply] at h₀

private noncomputable def exampleAutomaton : ClosedInvariantAutomaton Bool Bool 1 where
  initial := {(false, 0)}
  invariant l := if l then {0, onePoint} else {0}
  flow _ _ := {0}
  source _ := false
  target _ := true
  guard _ := {0}
  reset e _ := if e then {onePoint, twoPoint} else {0}

private theorem firstJump : exampleAutomaton.JumpStep false (false, 0) (true, 0) := by
  exact .step 0 0 (by simp [exampleAutomaton]) (by simp [exampleAutomaton])
    (by simp [exampleAutomaton])

private theorem otherJump : exampleAutomaton.JumpStep true (false, 0) (true, onePoint) := by
  exact .step 0 onePoint (by simp [exampleAutomaton]) (by simp [exampleAutomaton])
    (by simp [exampleAutomaton])

example : ¬ exampleAutomaton.JumpStep false (false, 0) (true, onePoint) := by
  intro step
  cases step with
  | step _ _ _ h _ => exact onePoint_ne_zero (by simpa [exampleAutomaton] using h)

-- The second reset allows this coordinate, but the target invariant excludes it.
example : ¬ exampleAutomaton.JumpStep true (false, 0) (true, twoPoint) := by
  intro step
  cases step with
  | step _ _ _ _ h =>
    have h' : twoPoint = 0 ∨ twoPoint = onePoint := by simpa [exampleAutomaton] using h
    exact h'.elim twoPoint_ne_zero twoPoint_ne_onePoint

example : ¬ exampleAutomaton.JumpStep true (false, onePoint) (true, onePoint) := by
  intro step
  cases step with
  | step _ _ h _ _ => exact onePoint_ne_zero (by simpa [exampleAutomaton] using h)

private theorem positiveDwell : exampleAutomaton.TimeStep 1 (false, 0) (false, 0) := by
  refine .segment false 1 (by norm_num) (fun _ : ℝ ↦ (0 : Point)) continuousOn_const ?_ ?_
  · intro _ _
    simp [exampleAutomaton]
  · intro _ _
    exact ⟨0, by simp [exampleAutomaton], hasDerivWithinAt_const _ _ _⟩

example : ¬ exampleAutomaton.TimeStep 1 (false, 0) (false, onePoint) := by
  intro step
  exact onePoint_ne_zero (by simpa [exampleAutomaton] using step.endpoint_mem.2)

example : ¬ exampleAutomaton.TimeStep 0 (false, onePoint) (false, onePoint) := by
  intro step
  exact onePoint_ne_zero (by simpa [exampleAutomaton] using step.endpoint_mem.1)

example : exampleAutomaton.Reachable (true, onePoint) := by
  apply (exampleAutomaton.reachable_iff_timedPath _).2
  refine ⟨(false, 0), by simp [exampleAutomaton], ?_⟩
  exact ((Relation.ReflTransGen.single ⟨.inl 1, .time positiveDwell⟩).tail
    ⟨.inl 1, .time positiveDwell⟩).tail ⟨.inr true, .jump otherJump⟩

example : exampleAutomaton.Transition (.inr false) (false, 0) (true, 0) :=
  .jump firstJump

-- The initial coordinate does not satisfy the source invariant. Its guard still permits a jump.
private noncomputable def outsideStart : ClosedInvariantAutomaton Bool Bool 1 :=
  { exampleAutomaton with
    initial := {(false, onePoint)}
    guard _ := {onePoint} }

private theorem outsideJump : outsideStart.JumpStep true (false, onePoint) (true, onePoint) := by
  exact .step onePoint onePoint (by simp [outsideStart]) (by simp [outsideStart, exampleAutomaton])
    (by simp [outsideStart, exampleAutomaton])

example : outsideStart.Reachable (true, onePoint) := by
  exact (outsideStart.reachable_iff_timedPath _).2
    ⟨(false, onePoint), by simp [outsideStart], .single ⟨.inr true, .jump outsideJump⟩⟩

-- The empty execution reaches its initial state without claiming any time step is enabled.
example : outsideStart.Reachable (false, onePoint) := by
  exact (outsideStart.reachable_iff_timedPath _).2
    ⟨(false, onePoint), by simp [outsideStart], .refl⟩

example : ¬ outsideStart.TimeStep 0 (false, onePoint) (false, onePoint) := by
  intro step
  exact onePoint_ne_zero (by simpa [outsideStart, exampleAutomaton] using step.endpoint_mem.1)

end ControlTheory.Hybrid
