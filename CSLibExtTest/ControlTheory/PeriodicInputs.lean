/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.PeriodicInputs

open ControlTheory

private def alternating (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 2

private theorem alternating_period (n : ℕ) : alternating (n + 2) = alternating n := by
  unfold alternating
  rw [show (n + 2) % 2 = n % 2 by omega]

private def decimal : Cslib.FLTS ℕ ℕ := ⟨fun x u => x * 10 + u⟩

private theorem decimal_periodMap (x : ℕ) :
    periodMap decimal alternating 2 x = (x * 10 + 1) * 10 + 2 := by
  unfold periodMap
  rw [trajectory_succ, trajectory_succ, trajectory_zero]
  rfl

-- The period map appends 12 twice; the remaining prefix appends 1.
example : trajectory decimal 0 alternating 5 = 12121 := by
  have h := trajectory_period_mul_add decimal 0 alternating 2 alternating_period 2 1
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
    decimal_periodMap, decimal_periodMap] at h
  refine h.trans ?_
  rw [trajectory_succ, trajectory_zero]
  rfl

-- Periodic inputs alone do not force the state trajectory to repeat.
example : ¬ ∀ n, trajectory decimal 0 alternating (n + 2) = trajectory decimal 0 alternating n := by
  intro h
  have hx := (trajectory_periodic_iff_periodMap_eq decimal 0 alternating 2 alternating_period).mp h
  rw [decimal_periodMap] at hx
  exact Nat.noConfusion hx

private def latch : Cslib.FLTS ℕ ℕ := ⟨fun _ u => u⟩

-- Starting at the last value of the input period gives a repeating trajectory for the latch.
example (n : ℕ) : trajectory latch 2 alternating (n + 2) = trajectory latch 2 alternating n := by
  apply (trajectory_periodic_iff_periodMap_eq latch 2 alternating 2 alternating_period).mpr _ n
  unfold periodMap
  rw [trajectory_succ]
  rfl
