/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ThreeCounterSimulation

/-!
# Tests for binary counter-machine simulation

The examples check counter instruction effects, boundary halting and input corollaries.
`CSLibExtTest.TheoryOfComputation.ThreeCounterSimulation.twoActionMachine` writes a bit,
moves in the chosen direction and halts.
`CSLibExtTest.TheoryOfComputation.ThreeCounterSimulation.twoAction_updates` applies
`Cslib.ThreeCounterSimulationWanted.threeCounterSimulation_wanted` to this three-state machine.
The movement examples use nonzero tape halves, both parities and both written bits.
-/

namespace CSLibExtTest.TheoryOfComputation.ThreeCounterSimulation

open Cslib.Decidability Cslib.ThreeCounterSimulationWanted Turing MetaMathlibExt.TM2Recursive

example : (counterStep [.inc 0] ⟨0, fun _ ↦ 5⟩).regs 0 = 6 := by decide

example : (counterStep [.dec 0] ⟨0, fun _ ↦ 5⟩).regs 0 = 4 := by decide

example : (counterStep [.dec 2] ⟨0, fun _ ↦ 0⟩).regs 2 = 0 := by decide

example : (counterStep [.jz 0 7] ⟨0, fun _ ↦ 5⟩).pc = 1 := by decide

example : (counterStep [.jz 2 7] ⟨0, fun _ ↦ 0⟩).pc = 7 := by decide

example : counterStep [.inc 0] ⟨7, fun _ ↦ 5⟩ = ⟨7, fun _ ↦ 5⟩ := rfl

example : atBoundary (fun (q : Fin 3) b ↦ 2 * q.val + cond b 1 0) 1 true 5 6
    ⟨3, fun i ↦ if i = 0 then 5 else if i = 1 then 6 else 0⟩ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i hi
  change (if i = 0 then 5 else if i = 1 then 6 else 0) = 0
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [h0, h1]

example : represents (fun (q : Fin 3) b ↦ 2 * q.val + cond b 1 0)
    ⟨0, ⟨false, ListBlank.mk [true, false, true], ListBlank.mk [false, true, true]⟩⟩
    ⟨0, fun i ↦ if i = 0 then 5 else if i = 1 then 6 else 0⟩ := by
  refine ⟨[true, false, true], [false, true, true], rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i hi
  change (if i = 0 then 5 else if i = 1 then 6 else 0) = 0
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [h0, h1]

private def twoActionMachine (d : Dir) (b : Bool) : TM0.Machine Bool (Fin 3) :=
  fun q _ ↦ if q = 0 then some (1, .write b) else
    if q = 1 then some (2, .move d) else none

private theorem twoAction_updates (d : Dir) (b : Bool) (L R : ℕ) :
    ∃ (four : List CounterInstr) (pc : Fin 3 → Bool → ℕ) (s : CounterState) (t : ℕ),
      0 < t ∧ atBoundary pc 0 false L R s ∧
        match d with
        | .left => atBoundary pc 2 (decide (L % 2 = 1)) (L / 2)
            (2 * R + cond b 1 0) ((counterStep four)^[t] s)
        | .right => atBoundary pc 2 (decide (R % 2 = 1))
            (2 * L + cond b 1 0) (R / 2) ((counterStep four)^[t] s) := by
  obtain ⟨_, four, _, _, pc, _, _, _, _, h⟩ :=
    threeCounterSimulation_wanted (Fin 3) (twoActionMachine d b)
  let s : CounterState := ⟨pc 0 false, fun i ↦ if i = 0 then L else if i = 1 then R else 0⟩
  have hs : atBoundary pc 0 false L R s := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro i hi
    change (if i = 0 then L else if i = 1 then R else 0) = 0
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [h0, h1]
  obtain ⟨t, ht, hb⟩ := h.2.2.2.2.2 0 1 2 false b L R d s
    (by simp [twoActionMachine]) (by simp [twoActionMachine]) hs
  exact ⟨four, pc, s, t, ht, hs, hb⟩

example : ∃ (four : List CounterInstr) (pc : Fin 3 → Bool → ℕ) (s : CounterState) (t : ℕ),
    0 < t ∧ atBoundary pc 0 false 5 6 s ∧
      atBoundary pc 2 true 2 13 ((counterStep four)^[t] s) := by
  simpa using twoAction_updates .left true 5 6

example : ∃ (four : List CounterInstr) (pc : Fin 3 → Bool → ℕ) (s : CounterState) (t : ℕ),
    0 < t ∧ atBoundary pc 0 false 4 7 s ∧
      atBoundary pc 2 false 2 14 ((counterStep four)^[t] s) := by
  simpa using twoAction_updates .left false 4 7

example : ∃ (four : List CounterInstr) (pc : Fin 3 → Bool → ℕ) (s : CounterState) (t : ℕ),
    0 < t ∧ atBoundary pc 0 false 5 6 s ∧
      atBoundary pc 2 false 11 3 ((counterStep four)^[t] s) := by
  simpa using twoAction_updates .right true 5 6

example : ∃ (four : List CounterInstr) (pc : Fin 3 → Bool → ℕ) (s : CounterState) (t : ℕ),
    0 < t ∧ atBoundary pc 0 false 4 7 s ∧
      atBoundary pc 2 true 8 3 ((counterStep four)^[t] s) := by
  simpa using twoAction_updates .right false 4 7

example (M : TM0.Machine Bool (Fin 3)) (step : CounterState → CounterState)
    (halted : CounterState → Prop) (pc : Fin 3 → Bool → ℕ)
    (h : binarySimulation M step halted pc) (hm : M 2 true = none)
    (s : CounterState) (hs : atBoundary pc 2 true 5 6 s) : halted s :=
  (h.2.1 2 true 5 6 s hs).mpr hm

example (M : TM0.Machine Bool (Fin 3)) (step : CounterState → CounterState)
    (halted : CounterState → Prop) (pc : Fin 3 → Bool → ℕ)
    (h : binarySimulation M step halted pc) (hm : M 1 false = some (2, .move .right))
    (s : CounterState) (hs : atBoundary pc 1 false 5 6 s) : ¬halted s := by
  intro hh
  have hc := (h.2.1 1 false 5 6 s hs).mp hh
  simp [hm] at hc

example (M : TM0.Machine Bool (Fin 3)) (step : CounterState → CounterState)
    (halted : CounterState → Prop) (pc : Fin 3 → Bool → ℕ)
    (h : binarySimulation M step halted pc) :
    TM0HaltsOn M [true, false, true] ↔
      ∃ (s : CounterState) (t : ℕ), atBoundary pc default true 0 2 s ∧ halted (step^[t] s) := by
  simpa [bitsVal] using h.2.2.2.2.1 [true, false, true]

end CSLibExtTest.TheoryOfComputation.ThreeCounterSimulation
