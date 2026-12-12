/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Foundations.Relation.RunSteps

/-! # Examples of replaying a partial step function -/

namespace Cslib.StepFunctionTest

open Cslib.StepFunction

/-- Count down by one, stopping at `0`. -/
private def pred? (n : ℕ) : Option ℕ := if n = 0 then none else some (n - 1)

-- Three steps from `5` reach `2`; from `2` the third step is undefined.
private theorem countdown : runSteps pred? 3 5 = some 2 ∧ runSteps pred? 3 2 = none := ⟨rfl, rfl⟩

-- Zero steps return the start, even where the step function is undefined.
private theorem zeroSteps : runSteps pred? 0 0 = some 0 := rfl

-- A run that stopped stays stopped when it is extended.
private theorem stoppedStays : runSteps pred? (3 + 2) 2 = none := by
  rw [runSteps_add, countdown.2]
  rfl

-- The executable replay matches CSLib's exact-length relation.
private theorem countdownRelates : Relation.RelatesInSteps (fun s t => pred? s = some t) 5 2 3 :=
  (runSteps_eq_some_iff pred? 3 5 2).mp countdown.1

-- Each step deletes one from the value and adds nothing: after three steps from `5`, `2 + 3 = 5`.
private theorem countdownLength : 2 + 3 * 1 =
    5 + ∑ i ∈ Finset.range 3, (runSteps pred? i 5).elim 0 (fun _ => 0) :=
  length_of_runSteps pred? id (fun _ => 0) 1
    (fun {x y} h => by
      unfold pred? at h
      split at h
      · cases h
      · cases h
        simp only [id]
        omega)
    countdown.1

end Cslib.StepFunctionTest
