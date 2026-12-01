/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.DiscreteTimeSystem

/-! # Importer tests for discrete-time trajectories -/

open ControlTheory

private def addSystem : DiscreteTimeSystem ℕ ℕ := ⟨fun xu => xu.1 + xu.2⟩

private def ramp (n : ℕ) : ℕ := n + 1

private theorem add_step (n : ℕ) :
    addSystem.trajectory 5 ramp (n + 1) = addSystem.trajectory 5 ramp n + (n + 1) :=
  addSystem.trajectory_succ 5 ramp n

private theorem atOne : addSystem.trajectory 5 ramp 1 = 6 :=
  (add_step 0).trans (congrArg (· + (0 + 1)) (addSystem.trajectory_zero 5 ramp))

private theorem atTwo : addSystem.trajectory 5 ramp 2 = 8 :=
  (add_step 1).trans (congrArg (· + (1 + 1)) atOne)

-- Input 0 is used at the first step; the later inputs are distinct.
example : addSystem.trajectory 5 ramp 3 = 11 :=
  (add_step 2).trans (congrArg (· + (2 + 1)) atTwo)

example : addSystem.observations (fun x => 2 * x) 5 ramp 2 = 16 :=
  (addSystem.observations_apply (fun x => 2 * x) 5 ramp 2).trans (congrArg (2 * ·) atTwo)

example : (DiscreteTimeSystem.autonomous Nat.succ).trajectory 4 (fun _ => ()) 1 = 5 :=
  calc
    _ = (DiscreteTimeSystem.autonomous Nat.succ).update
        ((DiscreteTimeSystem.autonomous Nat.succ).trajectory 4 (fun _ => ()) 0, ()) :=
      DiscreteTimeSystem.trajectory_succ _ _ _ 0
    _ = 5 := by simp

example : addSystem.toNondeterministic.IsTrajectory 5 ramp (addSystem.trajectory 5 ramp) :=
  (addSystem.toNondeterministic_isTrajectory_iff 5 ramp _).mpr rfl

private def branching : NondeterministicDiscreteTimeSystem Bool Unit :=
  ⟨fun xu => if xu.1 then {true} else Set.univ⟩

private def switchOn : ℕ → Bool
  | 0 => false
  | _ + 1 => true

-- The same state and input sequence admit two distinct runs.
example : branching.IsTrajectory false (fun _ => ()) (fun _ => false) ∧
    branching.IsTrajectory false (fun _ => ()) switchOn ∧
    (fun _ : ℕ => false) ≠ switchOn := by
  refine ⟨(branching.isTrajectory_iff _ _ _).mpr ⟨rfl, ?_⟩,
    (branching.isTrajectory_iff _ _ _).mpr ⟨rfl, ?_⟩, ?_⟩
  · intro n
    simp [branching]
  · intro n
    cases n <;> simp [branching, switchOn]
  · intro h
    have h₁ := congrFun h 1
    contradiction

private def deadEnd : NondeterministicDiscreteTimeSystem Unit Unit := ⟨fun _ => ∅⟩

-- A dead end does not acquire a default successor.
example (x : ℕ → Unit) : ¬ deadEnd.IsTrajectory () (fun _ => ()) x := by
  intro run
  have bad := ((deadEnd.isTrajectory_iff _ _ _).mp run).2 0
  simp [deadEnd] at bad
