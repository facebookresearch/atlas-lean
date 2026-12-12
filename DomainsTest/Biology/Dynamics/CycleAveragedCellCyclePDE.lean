/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

@[expose] public section

/-!
# Tests for the cycle-averaged cell-cycle model

The cycle length at unit speeds, and the travelling density `p φ t = exp((t - φ) log 2)`, which
doubles each unit of time: its derivatives in time and in position are computed here, so the
transport equation of `IsCellCycleSolution` is satisfied at the constant speed `v ≡ 1`.
-/

namespace DomainsTest.Biology.Dynamics.CycleAveragedCellCyclePDE

open Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

example : cycleLength 1 1 = 1 := by norm_num [cycleLength]

/-- The constant speed, both phases at speed one. -/
noncomputable def unitSpeed : ℝ → ℝ := fun _ => 1

example : IsTwoPhaseSpeed unitSpeed 1 1 :=
  { first_pos := one_pos
    second_pos := one_pos
    on_first := fun _ _ => rfl
    on_second := fun _ _ => rfl }

/-- The travelling density `p φ t = exp ((t - φ) log 2)`, which doubles each unit of time. -/
noncomputable def travelling : ℝ → ℝ → ℝ := fun φ t => Real.exp ((t - φ) * Real.log 2)

theorem travelling_hasDerivAt_time (φ t : ℝ) :
    HasDerivAt (fun s => travelling φ s) (Real.log 2 * travelling φ t) t := by
  have h : HasDerivAt (fun s : ℝ => (s - φ) * Real.log 2) (Real.log 2) t := by
    simpa using ((hasDerivAt_id t).sub_const φ).mul_const (Real.log 2)
  simpa [travelling, mul_comm] using h.exp

theorem travelling_deriv_space (φ t : ℝ) :
    deriv (fun ψ => travelling ψ t) φ = -(Real.log 2 * travelling φ t) := by
  have h : HasDerivAt (fun ψ : ℝ => (t - ψ) * Real.log 2) (-Real.log 2) φ := by
    simpa using ((hasDerivAt_const φ t).sub (hasDerivAt_id φ)).mul_const (Real.log 2)
  have hd := h.exp
  simp only [travelling]
  rw [hd.deriv]
  ring

/-- The travelling density satisfies the transport equation at unit speed: its time derivative is
minus its space derivative. -/
theorem travelling_transport (φ t : ℝ) :
    HasDerivAt (fun s => travelling φ s) (-(unitSpeed φ) * deriv (fun ψ => travelling ψ t) φ) t := by
  rw [travelling_deriv_space, unitSpeed]
  simpa using travelling_hasDerivAt_time φ t

end DomainsTest.Biology.Dynamics.CycleAveragedCellCyclePDE
