/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.CounterMachineAnnouncements

open Cslib.Decidability Cslib.Epistemic.Parameterized Cslib.Epistemic.Parameterized.CounterEncoding
open Cslib.CounterMachineEquivalenceWanted (instrReg)

namespace CounterMachineAnnouncementsTest

/-- The empty program halts at once, so its formula holds at some state, on any input. -/
example (x : ℕ) :
    ((complete (Option (Fin 1))).satSet (machineFormula (K := 1) [] x)).Nonempty :=
  (satSet_machineFormula_nonempty_iff (by simp) x).2 ⟨0, Nat.zero_le _⟩

/-- `jz 0 0` on input `0` jumps to itself forever. -/
private theorem loop_fixed :
    counterStep [.jz 0 0] (counterInit [0]) = counterInit [0] := by
  simp [counterStep, counterInit]

/-- So no state satisfies its formula. -/
example : (complete (Option (Fin 1))).satSet (machineFormula (K := 1) [.jz 0 0] 0) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, satSet_machineFormula_nonempty_iff (by simp [instrReg])]
  rintro ⟨t, ht⟩
  rw [counterExecN, Function.iterate_fixed loop_fixed] at ht
  simp [counterInit] at ht

/-- On input `1`, `jz 0 0` moves past its one instruction, so its formula holds at some state. -/
example : ((complete (Option (Fin 1))).satSet (machineFormula (K := 1) [.jz 0 0] 1)).Nonempty :=
  (satSet_machineFormula_nonempty_iff (by simp [instrReg]) 1).2
    ⟨1, by simp [counterExecN, counterStep, counterInit]⟩

/-- `inc 0; jz 1 0` increments counter `0` forever, as counter `1` stays `0`. -/
private theorem grow_invariant :
    ∀ t, ((counterExecN [.inc 0, .jz 1 0] t (counterInit [0])).pc = 0 ∨
        (counterExecN [.inc 0, .jz 1 0] t (counterInit [0])).pc = 1) ∧
      (counterExecN [.inc 0, .jz 1 0] t (counterInit [0])).regs 1 = 0
  | 0 => by simp [counterExecN, counterInit]
  | t + 1 => by
    obtain ⟨hpc, hr⟩ := grow_invariant t
    rw [counterExecN, Function.iterate_succ_apply']
    rw [counterExecN] at hpc hr
    rcases hpc with hpc | hpc <;> simp [counterStep, hpc, hr]

/-- So no state satisfies its formula, though every word of the run eventually overflows. -/
example :
    (complete (Option (Fin 2))).satSet (machineFormula (K := 2) [.inc 0, .jz 1 0] 0) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, satSet_machineFormula_nonempty_iff (by simp [instrReg])]
  rintro ⟨t, ht⟩
  rcases (grow_invariant t).1 with h | h <;> simp [h] at ht

end CounterMachineAnnouncementsTest
