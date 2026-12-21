/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.PeriodicPhaseClock

open ControlTheory

private def timedStep (t x u : Nat) : Nat := x + (if t % 2 = 0 then u else 2 * u)

private theorem timedStep_periodic (t : Nat) : timedStep (t + 2) = timedStep t := by
  have samePhase : (t + 2) % 2 = t % 2 := by omega
  funext x u
  simp only [timedStep, samePhase]

private def clocked := phaseClockSystem 2 (by decide) (fun k => timedStep k.val)
private def input (_ : Nat) : Nat := 3

-- Starting at time 3, the step uses the odd phase (doubling the input), then wraps to zero.
private theorem first : trajectory clocked (phaseAt 2 (by decide) 3, 1) input 1 = (0, 7) := by
  change trajectory clocked (phaseAt 2 (by decide) 3, 1) input (0 + 1) = (0, 7)
  rw [trajectory_succ, trajectory_zero]
  rfl

-- The phase returns to its initial value after two steps, but the plant state does not.
private theorem second : trajectory clocked (phaseAt 2 (by decide) 3, 1) input 2 = (1, 10) := by
  change trajectory clocked (phaseAt 2 (by decide) 3, 1) input (1 + 1) = (1, 10)
  rw [trajectory_succ, first]
  rfl

-- Any run with the prescribed start and absolute-time update gives the same endpoint.
example (run : Nat → Nat) (h₀ : run 0 = 1)
    (update : ∀ n, run (n + 1) = timedStep (3 + n) (run n) (input n)) : run 2 = 10 := by
  have eqRun := (periodicPhaseClock_trajectory_iff timedStep 2 (by decide)
    timedStep_periodic 3 1 input run).mp ⟨h₀, update⟩
  exact (congrFun eqRun 2).trans (congrArg Prod.snd second)
