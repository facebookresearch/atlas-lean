/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.InjectivePeriodicity

open ControlTheory

private def toggleWhen : Cslib.FLTS Bool Bool := ⟨fun x u => if u then !x else x⟩
private def alternating (n : ℕ) : Bool := n % 2 == 0

private theorem updatesInjective (u : Bool) : Function.Injective (fun x => toggleWhen.tr x u) := by
  intro x y h
  cases u <;> cases x <;> cases y <;> first | rfl | contradiction

private theorem inputPeriod (n : ℕ) : alternating (n + 2) = alternating n := by
  unfold alternating
  rw [Nat.add_mod_right]

-- A single input period need not return the state to its start.
example : trajectory toggleWhen false alternating 2 ≠ false := by
  simp only [trajectory_succ, trajectory_zero]
  intro h
  exact Bool.noConfusion h

-- Two input periods work at all offsets, for either initial state.
example (x : Bool) (n : ℕ) :
    trajectory toggleWhen x alternating (n + 4) = trajectory toggleWhen x alternating n :=
  trajectory_common_period_factorial toggleWhen x alternating updatesInjective 2 (by decide)
    inputPeriod n
