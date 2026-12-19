/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Discrete-time trajectories with idle steps

Add an idle input that leaves the state unchanged. A Boolean schedule selects which
steps consume the next input from the original stream. The scheduled trajectory and its
observations coincide with the originals at the number of steps taken so far. If that count
is unbounded, every original time is represented, so invariants over observations also reflect.
-/

@[expose] public section

namespace ControlTheory

variable {X U O : Type*}

/-- Lift inputs to `Option`, with `none` leaving the state unchanged. -/
def idleSystem (S : Cslib.FLTS X U) : Cslib.FLTS X (Option U) :=
  ⟨fun x u => match u with
    | none => x
    | some a => S.tr x a⟩

@[simp] theorem idleSystem_tr_none (S : Cslib.FLTS X U) (x : X) :
    (idleSystem S).tr x none = x := rfl

@[simp] theorem idleSystem_tr_some (S : Cslib.FLTS X U) (x : X) (u : U) :
    (idleSystem S).tr x (some u) = S.tr x u := rfl

/-- Count the scheduled active steps strictly before the given time. -/
def activeStepCount (active : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if active n then activeStepCount active n + 1 else activeStepCount active n

/-- At an active step, consume the next input; at an idle step, consume none. -/
def scheduledInputs (active : ℕ → Bool) (input : ℕ → U) (n : ℕ) : Option U :=
  if active n then some (input (activeStepCount active n)) else none

/-- At scheduled time `n`, the state is the original state after the active steps before `n`. -/
theorem trajectory_scheduledInputs (S : Cslib.FLTS X U) (x : X) (input : ℕ → U)
    (active : ℕ → Bool) (n : ℕ) :
    trajectory (idleSystem S) x (scheduledInputs active input) n =
      trajectory S x input (activeStepCount active n) := by
  induction n with
  | zero => simp only [activeStepCount, trajectory_zero]
  | succ n ih =>
    rw [trajectory_succ, ih]
    by_cases h : active n = true
    · simp only [activeStepCount, scheduledInputs, ite_eq_left h,
        idleSystem_tr_some, trajectory_succ]
    · simp only [activeStepCount, scheduledInputs, ite_eq_right h, idleSystem_tr_none]

/-- Observations are reindexed by the same count of active steps. -/
theorem observations_scheduledInputs (S : Cslib.FLTS X U) (observe : X → O) (x : X)
    (input : ℕ → U) (active : ℕ → Bool) (n : ℕ) :
    observations (idleSystem S) observe x (scheduledInputs active input) n =
      observations S observe x input (activeStepCount active n) := by
  rw [observations_apply, observations_apply, trajectory_scheduledInputs]

/-- The count visits every value up to its value at time `n`; an active step cannot skip a count. -/
theorem exists_activeStepCount_eq_of_le (active : ℕ → Bool) (n k : ℕ)
    (hk : k ≤ activeStepCount active n) :
    ∃ t ≤ n, activeStepCount active t = k := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, (Nat.eq_zero_of_le_zero hk).symm⟩
  | succ n ih =>
    by_cases hle : k ≤ activeStepCount active n
    · obtain ⟨t, ht, he⟩ := ih hle
      exact ⟨t, ht.trans (Nat.le_succ n), he⟩
    · have hstep : activeStepCount active (n + 1) ≤ activeStepCount active n + 1 := by
        change (if active n then activeStepCount active n + 1 else activeStepCount active n) ≤
          activeStepCount active n + 1
        split
        · exact Nat.le_refl _
        · exact Nat.le_succ _
      exact ⟨n + 1, Nat.le_refl _, by omega⟩

/-- For an unbounded active-step count, a predicate holds at every scheduled observation
exactly when it holds at every observation of the original run. -/
theorem forall_observations_scheduledInputs_iff (S : Cslib.FLTS X U) (observe : X → O) (x : X)
    (input : ℕ → U) (active : ℕ → Bool) (unbounded : ∀ k, ∃ n, k ≤ activeStepCount active n)
    (P : O → Prop) :
    (∀ n, P (observations (idleSystem S) observe x (scheduledInputs active input) n)) ↔
      ∀ k, P (observations S observe x input k) := by
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := unbounded k
    obtain ⟨t, _, ht⟩ := exists_activeStepCount_eq_of_le active n k hn
    simpa only [observations_scheduledInputs, ht] using h t
  · intro h n
    rw [observations_scheduledInputs]
    exact h (activeStepCount active n)

/-- An all-idle stream holds the initial state even if the original input type is empty. -/
theorem trajectory_idle (S : Cslib.FLTS X U) (x : X) (n : ℕ) :
    trajectory (idleSystem S) x (fun _ => none) n = x := by
  induction n with
  | zero => exact trajectory_zero _ _ _
  | succ n ih => rw [trajectory_succ, idleSystem_tr_none, ih]

end ControlTheory
