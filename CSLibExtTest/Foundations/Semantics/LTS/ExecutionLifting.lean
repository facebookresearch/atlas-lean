/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.ExecutionLifting

open Cslib Cslib.LTS

private def latch : LTS Bool Bool := ⟨fun x u y => y = (x || u)⟩
private def latchWithFlag : LTS (Bool × Bool) Bool := ⟨fun x u y => y.1 = (x.1 || u)⟩
private def latchLabels : ωSequence Bool := ⟨fun n : ℕ => n == 0⟩
private def latchStates : ωSequence Bool := ⟨fun n : ℕ => n != 0⟩

private theorem latchRun : latch.OmegaExecution latchStates latchLabels := by
  intro n
  cases n <;> rfl

-- The abstract state changes when the first label arrives. A lift starts at the supplied flag.
example : ∃ xs : ωSequence (Bool × Bool), xs 0 = (false, true) ∧
    latchWithFlag.OmegaExecution xs latchLabels ∧ ∀ n, (xs n).1 = latchStates n := by
  have forward : IsSimulationMap latchWithFlag latch Prod.fst := fun _ _ _ h => h
  have back : IsSimulation latch latchWithFlag (fun y x => x.1 = y) := by
    rintro _ x rfl u y hy
    exact ⟨(y, !x.2), hy, rfl⟩
  exact (omegaExecution_iff_exists_anchored_lift forward back (false, true) latchStates
    latchLabels rfl).mp latchRun

private def dead : LTS Bool Bool := ⟨fun _ _ _ => False⟩

-- Preserving existing transitions alone does not let a dead start lift the abstract run.
example : IsSimulationMap dead latch (fun x => x) ∧
    ¬ ∃ xs : ωSequence Bool, xs 0 = false ∧ dead.OmegaExecution xs latchLabels := by
  refine ⟨fun _ _ _ h => h.elim, ?_⟩
  rintro ⟨xs, _, h⟩
  exact h 0
