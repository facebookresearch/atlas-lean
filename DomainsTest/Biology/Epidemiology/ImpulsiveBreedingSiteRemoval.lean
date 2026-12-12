/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
import Mathlib.Tactic.NormNum

open Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval

private def schedule : PulseSchedule := ⟨1, 2, 10⟩

-- At a pulse the incoming value has already been reduced; the time-zero
-- initial value is not pulsed again.
example (removal : ℕ → ℝ) (initial : ℝ) :
    schedule.capacity removal initial 0 = initial := by
  simp [schedule, PulseSchedule.capacity, PulseSchedule.postPulse, PulseSchedule.regrow]

example (removal : ℕ → ℝ) (initial : ℝ) :
    schedule.capacity removal initial 1 =
      (1 - removal 0) * (10 + (initial - 10) * Real.exp (-2)) := by
  simp [schedule, PulseSchedule.capacity, PulseSchedule.postPulse, PulseSchedule.regrow]

-- A time strictly inside the first interval has not reached any removal.
example (removal : ℕ → ℝ) (initial : ℝ) :
    schedule.capacity removal initial (1 / 2) = 10 + (initial - 10) * Real.exp (-1) := by
  have hfloor : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  norm_num [schedule, PulseSchedule.capacity, hfloor, PulseSchedule.postPulse, PulseSchedule.regrow]

-- At the aquatic ceiling recruitment vanishes, even with adults present.
example (p : Rates) (capacity adults : ℝ) (hcapacity : capacity ≠ 0) :
    (p.velocity capacity (capacity, adults)).1 =
      -((p.maturation + p.aquaticMortality) * capacity) := by
  simp [Rates.velocity, hcapacity]
