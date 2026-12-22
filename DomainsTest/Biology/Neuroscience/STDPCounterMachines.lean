/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.STDPCounterMachines
import Mathlib.Tactic.NormNum

open STDPCounterMachine

-- Algorithm 1, line 30: a move from 1 to 0 in a two-state machine.
-- Evaluate the signed formula in the integers, not with truncated natural subtraction.
example : 3 * ((2 - 1 : ℤ) - (0 - 1)) + 1 = 7 ∧ (7 : ℤ) > 3 := by decide
example : triggerIndex 1 1 0 = 1 ∧ triggerIndex 1 0 1 = 1 := by decide
example : triggerIndex 4 1 4 = 4 ∧ triggerIndex 4 4 1 = 4 := by decide

-- A subthreshold analog read must not change the state synapse.
example : statePlasticity (1/10) (9/10) (1/10) (3/10) 1 0 0 (3/10) = 3/10 := by
  norm_num [statePlasticity, min_def, max_def]

-- The geometric rule has a hard floor at zero, but no largest encoded counter.
example : counterPlasticity 0 0 1 1 0 = 0 := by norm_num [counterPlasticity, max_def]
example : counterPlasticity (7/8) 1 0 0 1 = 15/16 := by norm_num [counterPlasticity]
example : counterPlasticity (7/8) 0 1 1 0 = 3/4 := by norm_num [counterPlasticity, max_def]
example : counterPlasticity (7/8) 1 1 1 1 = 7/8 := by norm_num [counterPlasticity]

-- The only transition consumes the input bit 0 and enters the final state. In particular
-- there is no epsilon detector anywhere. Use the production machine and circuit APIs.
private def readZero : Row 1 0 := ⟨0, some false, fun _ => false, 1, fun _ => .stay⟩

private def acceptsZero : Machine 1 0 where
  rows := [readZero]
  final q := decide (q = 1)
  uniqueKey := by simp
  distinctRows := by simp
  exclusive := by simp [readZero]

private def finalZero : Config 1 0 := ⟨1, [], fun _ => 0⟩

example : machineStep acceptsZero (initial 1 0 [false]) = some (some false, finalZero) := by rfl
example : machineStep acceptsZero finalZero = none := by rfl
example : ∀ r ∈ acceptsZero.rows, r.label ≠ none := by simp [acceptsZero, readZero]

-- The zero word is accepted, not because a terminal epsilon detector fires, but because the
-- word has actually been exhausted, the machine has halted, and the state is final.
example : ∃ i c, sample (machineStep acceptsZero) (initial 1 0 [false]) i = some c ∧
    acceptingHalt acceptsZero c := by
  exact ⟨1, finalZero, rfl, rfl, rfl, rfl⟩

example : ∃ i s, sample (circuitStep acceptsZero (1/4) (3/4) (1/4))
    (initialNetwork 0 (1/4) [false]) i = some s ∧
    circuitStep acceptsZero (1/4) (3/4) (1/4) s = none ∧ s.input.c14 = 0 ∧
    ∃ q, acceptsZero.final q = true ∧ s.control = 1/4 + q.val * (1/4) := by
  apply (circuit_accepts_iff acceptsZero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) [false]).mpr
  exact ⟨1, finalZero, rfl, rfl, rfl, rfl⟩

-- An infinite epsilon loop consumes no bit. At every finite prefix its successor exists.
private def epsilonRow : Row 0 0 := ⟨0, none, fun _ => false, 0, fun _ => .stay⟩

private def epsilonLoop : Machine 0 0 where
  rows := [epsilonRow]
  final _ := true
  uniqueKey := by simp
  distinctRows := by simp
  exclusive := by simp [epsilonRow]

example (n : ℕ) : sample (machineStep epsilonLoop) (initial 0 0 [true]) n =
    some (initial 0 0 [true]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sample, ih]; rfl

private def firstPop (b : Bool) : InputCells :=
  let silent : InputCells := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let loaded := inputTick (if b then 0 else 1) (if b then 1 else 0) 0 0 silent
  inputTick 0 0 0 0 (inputTick 0 0 0 0 (inputTick 0 0 1 0 loaded))

-- These inspect named cells, not c10: exchanging both the cells and their coefficients
-- leaves the downstream stack correct and cannot be detected by a stack-only test.
example : ((firstPop false).c8, (firstPop false).c9) = (1, 0) := by
  norm_num [firstPop, inputTick, spike, sigmoid, min_def, max_def]

example : ((firstPop true).c8, (firstPop true).c9) = (0, 1) := by
  norm_num [firstPop, inputTick, spike, sigmoid, min_def, max_def]

-- There are 23 ticks per period for the one-state machine. With a nonempty stack, c12 and c13
-- have genuinely different values: the first period exchanges them and every period toggles.
private def loopPhase (b : Bool) := snapshot (1/4) (1/4) (initial 0 0 [true]) b

private theorem loopPeriod (b : Bool) :
    runPeriod epsilonLoop (1/4) (3/4) (1/4) (loopPhase b) =
      some ((some none, quietStart 0 (loopPhase (!b))), 0) := by
  have h := fullPeriod_epsilon epsilonLoop (lo := 1/4) (hi := 3/4) (η := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (initial 0 0 [true])
    (initial 0 0 [true]) b (by rfl)
  cases b <;> exact h

example (n : ℕ) : sample (periodStep epsilonLoop (1/4) (3/4) (1/4)) (loopPhase true) n =
    some (loopPhase (Bool.not^[n] true)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sample, ih]; simp only [Option.bind_some, periodStep, loopPeriod];
                 rw [Function.iterate_succ_apply']; rfl

example : ((loopPhase true).input.c12, (loopPhase true).input.c13, (loopPhase true).input.c14) =
      (0, 3/4, 3/4) ∧
    ((loopPhase false).input.c12, (loopPhase false).input.c13, (loopPhase false).input.c14) =
      (3/4, 0, 3/4) := by
  norm_num [loopPhase, snapshot, initial, stackWeight]

-- A finite accepting run is also accepted when the driver executes all padding ticks.
example : ∃ i s, sample (periodStep acceptsZero (1/4) (3/4) (1/4))
    (initialNetwork 0 (1/4) [false]) i = some s ∧
    periodStep acceptsZero (1/4) (3/4) (1/4) s = none ∧ s.input.c14 = 0 ∧
    ∃ q, acceptsZero.final q = true ∧ s.control = 1/4 + q.val * (1/4) := by
  apply (fullPeriod_accepts_iff acceptsZero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) [false]).mpr
  exact ⟨1, finalZero, rfl, rfl, rfl, rfl⟩

-- Two increasing triples fill six drive ticks after a regular probe, hence 24 ticks exactly.
-- At tick 23 post spikes; at tick 24 the registered upper comparator is high, even though
-- the state pair is silent. Removing this last comparator pulse would invalidate this test.
private def jumpRow : Row 2 1 := ⟨0, some false, fun _ => false, 2, fun _ => .stay⟩

private def jump : Machine 2 1 where
  rows := [jumpRow]
  final q := decide (q = 2)
  uniqueKey := by simp
  distinctRows := by simp
  exclusive := by simp [jumpRow]

private def jumpStart := snapshot (1/4) (1/4) (initial 2 1 [false]) true
private def jumpFinish : Config 2 1 := ⟨2, [], fun _ => 0⟩

private theorem jumpTap : (driveTap (1/4) (3/4) (1/4) jumpStart.control jumpRow).2 = 1 := by
  norm_num [driveTap, tappedChain, tappedTick, stateTick, jumpStart, snapshot, initial,
    jumpRow, triggerIndex, trainLength, Nat.dist, statePlasticity, spike, sigmoid, min_def, max_def]

private theorem jumpReport : (circuitBlock jump (1/4) (3/4) (1/4) jumpStart).2 = 24 ∧
    runPeriod jump (1/4) (3/4) (1/4) jumpStart =
      some ((some (some false), upperStart 2 true (snapshot (1/4) (1/4) jumpFinish false)), 0) := by
  obtain ⟨cost, h⟩ := fullPeriod_regular_noPadding jump (lo := 1/4) (hi := 3/4) (η := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (initial 2 1 [false])
    true false [] jumpRow rfl (by rfl) (by rfl) (by decide)
  refine ⟨cost, ?_⟩
  change runPeriod jump (1/4) (3/4) (1/4) jumpStart = some ((some (some false), upperStart 2
    (threshold (driveTap (1/4) (3/4) (1/4) jumpStart.control jumpRow).2)
    (snapshot (1/4) (1/4) jumpFinish false)), 0) at h
  rw [jumpTap] at h
  simpa only [threshold, le_refl, decide_true] using h

example : ∃ f, runPeriod jump (1/4) (3/4) (1/4) jumpStart = some ((some (some false), f), 0) ∧
    f.probe.upper jumpRow = true ∧ f.probe.lower jumpRow = false ∧ f.probe.out jumpRow = false ∧
    f.probe.state.weight = 3/4 ∧ (f.probe.counters 0).weight = 0 ∧ f.input.c14 = 0 := by
  refine ⟨_, jumpReport.2, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · norm_num [upperStart, quietStart, snapshot, jumpFinish]
  · norm_num [upperStart, quietStart, snapshot, jumpFinish, restingCounter, counterWeight]

-- The very next tic can start an epsilon probe: the old upper is high at the boundary but
-- cannot fire a detector. The compared frames agree after every nonempty future prefix.
example (next : Option (Option Bool)) (later : List (Option (Option Bool))) :
    let s := snapshot (1/4) (1/4) jumpFinish false
    probeRun (1/4) (3/4) (1/4) (next :: later) (upperStart 2 true s).probe =
      probeRun (1/4) (3/4) (1/4) (next :: later) (quietStart 2 s).probe :=
  (handoff_future (m := 2) (1/4) (3/4) (1/4) _ true).2 next later

-- Tick 25 starts the next epsilon probe immediately, with the upper line still high at its
-- input. Both the upper line and the detector output are now low, not a second transition.
example : let f := (upperStart 2 true (snapshot (1/4) (1/4) jumpFinish false)).probe
    let next := probeTick (1/4) (3/4) (1/4) {f with pulse := some none}
    next.upper jumpRow = false ∧ next.out jumpRow = false := by
  norm_num [probeTick, upperStart, quietStart, snapshot, jumpFinish, jumpRow, threshold,
    restingCounter, detectorOutput, List.ofFn_succ, List.ofFn_zero]
