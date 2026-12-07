/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Distributed.FloodSet

set_option autoImplicit false

namespace Cslib.Distributed.CrashConsensus

/-- Inputs `(2, 0, 1)` for the no-crash agreement test. -/
def xAllCorrect : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | _ => 1

/-- All-correct crash pattern. -/
def πAllCorrect : CrashPattern (Fin 3) := fun _ => none

/-- Inputs `(2, 1, 0)`: the crasher (process 2) holds the unique minimum. -/
def xOneCrash : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | _ => 0

/-- Process 2 crashes in round 0, delivering only to process 0. -/
def πOneCrash : CrashPattern (Fin 3) :=
  fun j => if j = 2 then some (0, {0}) else none

/-- No-crash agreement: after 1 round every process decides 0, the min input. -/
example : (floodSet (Fin 3) ℕ).decision xAllCorrect πAllCorrect 1 0 = 0 := by decide
example : (floodSet (Fin 3) ℕ).decision xAllCorrect πAllCorrect 1 1 = 0 := by decide
example : (floodSet (Fin 3) ℕ).decision xAllCorrect πAllCorrect 1 2 = 0 := by decide

/-- One crash: after 1 round the two correct processes disagree (0 vs 1). -/
example : (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 1 0 = 0 := by decide
example : (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 1 1 = 1 := by decide
example : (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 1 0 ≠
    (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 1 1 := by decide

/-- One crash: after 2 rounds both correct processes decide the minimum 0. -/
example : (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 2 0 = 0 := by decide
example : (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 2 1 = 0 := by decide

/-- Validity: each decided value above is some process's input. -/
example : ∃ j, xAllCorrect j = (floodSet (Fin 3) ℕ).decision xAllCorrect πAllCorrect 1 0 :=
  ⟨1, by decide⟩
example : ∃ j, xAllCorrect j = (floodSet (Fin 3) ℕ).decision xAllCorrect πAllCorrect 1 1 :=
  ⟨1, by decide⟩
example : ∃ j, xAllCorrect j = (floodSet (Fin 3) ℕ).decision xAllCorrect πAllCorrect 1 2 :=
  ⟨1, by decide⟩
example : ∃ j, xOneCrash j = (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 1 0 :=
  ⟨2, by decide⟩
example : ∃ j, xOneCrash j = (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 1 1 :=
  ⟨1, by decide⟩
example : ∃ j, xOneCrash j = (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 2 0 :=
  ⟨2, by decide⟩
example : ∃ j, xOneCrash j = (floodSet (Fin 3) ℕ).decision xOneCrash πOneCrash 2 1 :=
  ⟨2, by decide⟩

/-- `floodSet_solves` applies at these types for `f = 0` and `f = 1`. -/
example : (floodSet (Fin 3) ℕ).Solves 0 (0 + 1) := floodSet_solves (Fin 3) ℕ 0
example : (floodSet (Fin 3) ℕ).Solves 1 (1 + 1) := floodSet_solves (Fin 3) ℕ 1

end Cslib.Distributed.CrashConsensus
