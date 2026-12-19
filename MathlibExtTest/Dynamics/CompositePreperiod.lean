/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.CompositePreperiod

open Function

private def forget (x : Bool × Bool) : Bool := x.1
private def enter (x : Bool) : Bool × Bool := (!x, true)
private def start : Bool × Bool := (false, false)

private theorem rotatedAtZero :
    IsPeriodicPt (forget ∘ enter) 2 ((forget ∘ enter)^[0] (forget start)) := by
  change (forget ∘ enter)^[2] (forget start) = forget start
  decide

private theorem originalNotAtZero :
    ¬ IsPeriodicPt (enter ∘ forget) 2 ((enter ∘ forget)^[0] start) := by
  change (enter ∘ forget)^[2] start ≠ start
  decide

-- The hidden flag is reset in the first step, so the upper bound can be attained.
example : IsLeast {k | IsPeriodicPt (enter ∘ forget) 2 ((enter ∘ forget)^[k] start)} 1 ∧
    IsLeast {k | IsPeriodicPt (forget ∘ enter) 2 ((forget ∘ enter)^[k] (forget start))} 0 := by
  constructor
  · refine ⟨composite_preperiod_entry_succ forget enter start 2 0 rotatedAtZero, ?_⟩
    intro k hk
    cases k with
    | zero => exact (originalNotAtZero hk).elim
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  · exact ⟨rotatedAtZero, fun _ _ ↦ Nat.zero_le _⟩

example : ∃ k, IsPeriodicPt (enter ∘ forget) 2 ((enter ∘ forget)^[k] start) :=
  (composite_eventual_periodic_iff forget enter start 2).mpr ⟨0, rotatedAtZero⟩
