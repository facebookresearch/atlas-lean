/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryInputFibers

open ControlTheory

private def readBit : Cslib.FLTS Bool (Bool × Bool) := ⟨fun _ u => u.1⟩
private def target (n : Nat) : Bool := decide (n = 1)
private def permit (n : Nat) (u : Bool × Bool) : Prop := u.2 = decide (n = 0)

-- The trajectory fixes the first input bit, and the time-dependent permission fixes the second.
example : ∃! u : Nat → Bool × Bool,
    target = trajectory readBit false u ∧ ∀ n, permit n (u n) := by
  apply (existsUnique_trajectoryInput_iff readBit false target permit).mpr
  refine ⟨rfl, fun n => ⟨(target (n + 1), decide (n = 0)), ⟨rfl, rfl⟩, ?_⟩⟩
  intro u hu
  exact Prod.ext hu.1 hu.2

-- Forbidding the prescribed first transition rules out the whole stream.
example : ¬ ∃ u : Nat → Bool × Bool, target = trajectory readBit false u ∧
    ∀ n, n = 0 → (u n).1 = false := by
  intro h
  obtain ⟨_, atZero⟩ := (exists_trajectoryInput_iff readBit false target
    (fun n a => n = 0 → a.1 = false)).mp h
  obtain ⟨a, move, allowed⟩ := atZero 0
  have hit : a.1 = true := move
  exact Bool.noConfusion (hit.symm.trans (allowed rfl))

-- A decoded input retains both bits and realizes exactly the state stream.
example (u : ∀ n, trajectoryInputFiber readBit target permit n) :
    target = trajectory readBit false (fun n => (u n).val) :=
  ((trajectoryInputFiberEquiv readBit target rfl permit).symm u).property.1
