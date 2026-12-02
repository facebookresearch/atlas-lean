/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Concurrency.BakeryLiveness

/-!
# Tests for starvation freedom of the bakery algorithm

* The schedule in which only `p0` moves, from `initial`, is a run and is
  weakly fair, but not fair: `p1` stays in `ncs` and never reaches its
  critical section, showing why `bakery_critical_infinitely_often` needs
  `Fair`.
* The alternating schedule satisfies `Fair`.
* `waitMeasure` values on concrete states, including the tie-break in
  favour of `p0`.
* The `p0`-only run is an infinite run of the bakery transition system.
-/

@[expose] public section

namespace Cslib.Algorithms.Concurrency.Bakery.Liveness.Tests

/-- The run in which only `p0` moves. -/
def p0Run (k : ℕ) : State := (step .p0)^[k] initial

/-- `p0` never schedules `p1`, so `p1` stays in its noncritical section. -/
theorem p0Run_pc_p1 (t : ℕ) : (p0Run t).pc .p1 = .ncs := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : p0Run (t + 1) = step .p0 (p0Run t) := by
      simp [p0Run, Function.iterate_succ_apply']
    rw [hstep, step_pc_of_ne (show (.p0 : Proc) ≠ .p1 by decide)]
    exact ih

/-- The `p0`-only schedule is a run from `initial`. -/
theorem p0Run_isRun : IsRun p0Run (fun _ => .p0) :=
  ⟨rfl, fun k => Function.iterate_succ_apply' _ _ _⟩

/-- The `p0`-only schedule is weakly fair: `p0` keeps moving, and `p1` never
leaves `ncs`, so it has no fairness obligation. -/
theorem p0Run_weakFair : WeakFair p0Run (fun _ => .p0) := by
  intro i k h
  cases i with
  | p0 => exact ⟨k, le_rfl, rfl⟩
  | p1 => exact absurd (p0Run_pc_p1 k) (h k le_rfl)

/-- The `p0`-only schedule is not fair: `p1` never moves. -/
example : ¬ Fair (fun _ => .p0) := by
  intro h
  obtain ⟨k', -, hk⟩ := h .p1 0
  simp at hk

/-- `p1` is still in its noncritical section after six `p0` moves. -/
example : (p0Run 6).pc .p1 = .ncs := p0Run_pc_p1 6

/-- An alternating schedule. -/
def altMover (k : ℕ) : Proc := if k % 2 = 0 then .p0 else .p1

/-- The alternating schedule satisfies `Fair`. -/
example : Fair altMover := by
  intro i k
  cases i with
  | p0 =>
    refine ⟨2 * k, by omega, ?_⟩
    have h0 : (2 * k) % 2 = 0 := by omega
    unfold altMover
    rw [if_pos h0]
  | p1 =>
    refine ⟨2 * k + 1, by omega, ?_⟩
    have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
    unfold altMover
    rw [if_neg h1]

/-- On the initial state, the other process is in `ncs`, so the measure is 5. -/
example : waitMeasure initial .p0 = 5 := rfl

/-- On the initial state, the other process is in `ncs`, so the measure is 5. -/
example : waitMeasure initial .p1 = 5 := rfl

/-- Both processes waiting with equal tickets. -/
def waitingTie : State :=
  ⟨fun _ => .waitNumber, fun _ => false, fun i => match i with | .p0 => 1 | .p1 => 1,
    fun _ => 0⟩

/-- With equal tickets, `p0` comes first: its measure is already 0. -/
example : waitMeasure waitingTie .p0 = 0 := rfl

/-- With equal tickets, `p1` is behind `p0`: its measure is 8. -/
example : waitMeasure waitingTie .p1 = 8 := rfl

/-- `p0` holds ticket 2 and `p1` holds ticket 1, both waiting. -/
def behindTie : State :=
  ⟨fun _ => .waitNumber, fun _ => false, fun i => match i with | .p0 => 2 | .p1 => 1,
    fun _ => 0⟩

/-- `p0` is behind `p1`'s ticket order: its measure is 8. -/
example : waitMeasure behindTie .p0 = 8 := rfl

/-- `p1` comes first: its measure is already 0. -/
example : waitMeasure behindTie .p1 = 0 := rfl

/-- The `p0`-only run is an infinite run of the bakery transition system. -/
example : Cslib.LTS.OmegaRun (lts := bakery) p0Run := IsRun.omegaRun p0Run_isRun

end Cslib.Algorithms.Concurrency.Bakery.Liveness.Tests
