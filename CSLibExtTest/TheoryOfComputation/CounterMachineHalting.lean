/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.CounterMachineHalting

open Cslib.Decidability

namespace CounterMachineHaltingTest

/-- The empty program halts at once on every input. -/
example (x : ℕ) : (counterEval [] [x]).Dom := counterEval_dom_iff.2 ⟨0, le_rfl⟩

/-- `jz 0 0` on input `0` jumps to itself forever, so it does not halt. -/
example : ¬ (counterEval [.jz 0 0] [0]).Dom := by
  rw [counterEval_dom_iff]
  rintro ⟨t, ht⟩
  have hfix : counterStep [.jz 0 0] (counterInit [0]) = counterInit [0] := by
    simp [counterStep, counterInit]
  rw [counterExecN, Function.iterate_fixed hfix] at ht
  simp [counterInit] at ht

/-- On input `1` it moves past its one instruction, and halts. -/
example : (counterEval [.jz 0 0] [1]).Dom :=
  counterEval_dom_iff.2 ⟨1, by simp [counterExecN, counterStep, counterInit]⟩

/-- Some program's halting problem is undecidable. -/
example : ∃ prog : List CounterInstr, ¬TM2Decidable fun x : ℕ ↦ (counterEval prog [x]).Dom :=
  exists_not_tm2Decidable_dom_counterEval

end CounterMachineHaltingTest
