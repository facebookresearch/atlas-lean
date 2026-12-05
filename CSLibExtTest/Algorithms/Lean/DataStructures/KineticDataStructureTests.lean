/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.KineticDataStructure
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

/-! A two-object discrete trace with repairs that can change the answer, or just its proof. -/

namespace Cslib.Algorithms.Lean.KineticDataStructure

-- A certificate asserts the sampled value of one object. The configuration reads only object `true`.
private def checkValue (label : Bool × Bool) : Certificate Bool Bool where
  support := {label.1}
  test x := decide (x label.1 = label.2)
  test_congr h := by rw [h label.1 (by simp)]

private def visible (x : Bool → Bool) : Bool := x true

private def stateFor (plans : FlightPlans Bool Bool) (t : ℕ) : ProofState (Bool × Bool) Bool :=
  ⟨plans true t, {(true, plans true t), (false, plans false t)}⟩

private def runFor (plans : FlightPlans Bool Bool) : Run checkValue visible where
  motion := ⟨plans, 3⟩
  state := stateFor plans
  sound t _ x h := by
    have hvisible := h (true, plans true t) (by simp [stateFor])
    simpa [visible, stateFor, checkValue] using hvisible
  valid t _ c hc := by
    rcases (Finset.mem_insert.mp hc) with h | h
    · subst c
      simp [checkValue, FlightPlans.positions]
    · obtain rfl := Finset.mem_singleton.mp h
      simp [checkValue, FlightPlans.positions]
  stable t _ h := by
    have htrue := h (true, plans true t) (by simp [stateFor])
    have hfalse := h (false, plans false t) (by simp [stateFor])
    change decide (plans true (t + 1) = plans true t) = true at htrue
    change decide (plans false (t + 1) = plans false t) = true at hfalse
    simp [stateFor, of_decide_eq_true htrue, of_decide_eq_true hfalse]

-- The visible object switches on at 2. The other switches on at 3, requiring an internal repair.
private def staggered (o : Bool) (t : ℕ) : Bool := if o then decide (2 ≤ t) else decide (3 ≤ t)

-- Same plan for the hidden object; the visible output never changes.
private def hiddenOnly (o : Bool) (t : ℕ) : Bool := if o then false else decide (3 ≤ t)

private def simultaneous (_ : Bool) (t : ℕ) : Bool := decide (2 ≤ t)

example : (stateFor staggered 0).queueKey checkValue staggered 0 3 (true, false) =
    (↑(2 : ℕ) : WithTop ℕ) := by decide

example : (stateFor staggered 0).queueKey checkValue staggered 0 3 (false, false) =
    (↑(3 : ℕ) : WithTop ℕ) := by decide

example : (stateFor staggered 0).nextFailureTime checkValue staggered 0 1 = ⊤ := by decide

example : (stateFor staggered 0).nextFailureTime checkValue staggered 0 3 =
    (↑(2 : ℕ) : WithTop ℕ) := by decide

example : (stateFor staggered 2).nextFailureTime checkValue staggered 2 3 =
    (↑(3 : ℕ) : WithTop ℕ) := by decide

example : visible (FlightPlans.positions staggered 1) = (stateFor staggered 0).value := by
  exact ProofState.configuration_eq_before_nextFailure checkValue
    ((runFor staggered).sound 0 (by decide))
    staggered (now := 0) (stop := 3) (by decide) (by decide) (by decide)

example : (runFor staggered).repairTicks = {1, 2} := by decide
example : (runFor staggered).externalTicks = {1} := by decide
example : (runFor staggered).internalTicks = {2} := by decide
example : (runFor hiddenOnly).externalTicks = ∅ := by decide
example : (runFor hiddenOnly).internalTicks = {2} := by decide

example : (runFor hiddenOnly).state 3 ≠ (runFor hiddenOnly).state 2 :=
  (runFor hiddenOnly).state_ne_of_mem_repairTicks (t := 2) (by decide)

-- Two certificates fail at time 2, but the run processes one repair batch.
example : (stateFor simultaneous 1).queueKey checkValue simultaneous 1 3 (false, false) =
    (stateFor simultaneous 1).queueKey checkValue simultaneous 1 3 (true, false) ∧
    (runFor simultaneous).repairTicks = {1} := by decide

example : affectedCertificates checkValue (stateFor staggered 1).active true = {(true, false)} :=
  by decide

-- Replacing the visible object's plan cancels its old key, without changing the other key.
example : (stateFor staggered 1).queueKey checkValue hiddenOnly 1 3 (true, false) = ⊤ := by
  rw [ProofState.queueKey_update checkValue _ staggered hiddenOnly (o := true)]
  · decide
  · intro o ho
    cases o with
    | false => rfl
    | true => exact (ho rfl).elim

example : (stateFor staggered 1).queueKey checkValue hiddenOnly 1 3 (false, false) =
    (stateFor staggered 1).queueKey checkValue staggered 1 3 (false, false) := by
  rw [ProofState.queueKey_update checkValue _ staggered hiddenOnly (o := true)]
  · decide
  · intro o ho
    cases o with
    | false => rfl
    | true => exact (ho rfl).elim

private def pulse : MotionArc Bool Bool := ⟨fun _ t => decide (t = 2), 3⟩

-- The false-to-true and true-to-false transitions both count, including the last sample.
example : pulse.certificateChanges (checkValue (true, true)) = 2 := by decide

private def compareRuns (m : Bool) : Run checkValue visible :=
  runFor (if m then staggered else hiddenOnly)

-- At the same factor the two separate maxima give a weak bound, but the hidden-only run
-- has a processed batch and no external event; it violates any finite same-motion bound.
example : WeaklyEfficientWithin (Finset.univ : Finset Bool) compareRuns 2 := by
  unfold WeaklyEfficientWithin
  decide

example (factor : ℕ) : ¬ StronglyEfficientWithin (Finset.univ : Finset Bool) compareRuns factor := by
  intro h
  have hbad := h false (Finset.mem_univ _)
  have hext : (compareRuns false).externalTicks.card = 0 := by decide
  have hrepair : (compareRuns false).repairTicks.card = 1 := by decide
  rw [hext, hrepair, Nat.mul_zero] at hbad
  exact Nat.not_succ_le_zero _ hbad

example : (stateFor staggered 1).active.card ≤ Fintype.card Bool * 1 := by
  apply card_active_le_of_local checkValue
  · intro c _
    exact ⟨c.1, by simp [checkValue]⟩
  · intro o
    cases o <;> decide

example : (runFor staggered).CompactWithin 1 := by
  apply Run.compactWithin_of_localWithin checkValue
  · intro _ _ c _
    exact ⟨c.1, by simp [checkValue]⟩
  · intro t ht o
    change t ≤ 3 at ht
    interval_cases t <;> cases o <;> decide

example : (runFor staggered).repairTicks.card ≤ (Finset.univ : Finset (Bool × Bool)).card * 1 := by
  apply Run.card_repairTicks_le_of_boundedChanges
  · intro _ _ _ _
    exact Finset.mem_univ _
  · rintro ⟨o, v⟩ _
    cases o <;> cases v <;> decide

-- Empty supports do not contribute incidences, so the hypothesis cannot be dropped.
private def constantCertificate (_ : Unit) : Certificate Bool Bool := ⟨∅, fun _ => true, fun _ => rfl⟩

example (o : Bool) : (affectedCertificates constantCertificate {()} o).card = 0 := by
  simp [affectedCertificates, Finset.bipartiteBelow, constantCertificate]

example : ¬ ({()} : Finset Unit).card ≤ Fintype.card Bool * 0 := by decide

end Cslib.Algorithms.Lean.KineticDataStructure
