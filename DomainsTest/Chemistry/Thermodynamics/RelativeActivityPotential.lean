/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.RelativeActivityPotential

/-!
# Checks for electrochemical potential and relative activity

The charged examples keep the electrical offset nonzero. Both activities in the Galvani
example are nonunit, so the order of the ratio and the sign of the charge affect the voltage.
The zero-temperature example tests totalized division, not a physical state.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.RelativeActivityPotential.Tests

private theorem unit_activity :
    electrochemicalPotential 7 2 3 4 (-2) 3 1 = -17 ∧
      electrochemicalPotential 7 2 3 4 (-2) 0 1 = 7 ∧ relativeActivity 7 7 2 3 4 (-2) 0 = 1 := by
  norm_num

private theorem charged_round_trip :
    relativeActivity (electrochemicalPotential 7 2 3 4 (-2) 3 5) 7 2 3 4 (-2) 3 = 5 ∧
      electrochemicalPotential 7 2 3 4 (-2) 3 (relativeActivity 11 7 2 3 4 (-2) 3) = 11 := by
  constructor
  · exact ((electrochemicalPotential_eq_iff (by norm_num) (by norm_num) (by norm_num)).1 rfl).symm
  · exact (electrochemicalPotential_eq_iff (by norm_num) (by norm_num)
      (relativeActivity_pos ..)).2 rfl

private theorem neutral_phase_invariance :
    electrochemicalPotential 7 2 3 4 0 (-3) 5 = electrochemicalPotential 7 2 3 4 0 8 5 := by
  simp

private theorem totalized_zero_temperature : relativeActivity 11 7 2 0 4 (-2) 3 = 1 := by
  simp [relativeActivity]

-- A divalent anion with an activity ratio of exp 2 has a phase-2-minus-phase-1 voltage of 3.
private theorem galvani_voltage (φ₂ : ℝ) :
    electrochemicalPotential 7 2 3 2 (-2) (-1) 2 =
      electrochemicalPotential 7 2 3 2 (-2) φ₂ (2 * Real.exp 2) ↔ φ₂ = 2 := by
  rw [equilibrium_iff_galvani (by norm_num) (by norm_num) (by norm_num)
    (mul_pos (by norm_num) (Real.exp_pos _))]
  rw [mul_comm 2 (Real.exp 2), mul_div_cancel_right₀ _ (by norm_num), Real.log_exp]
  norm_num
  constructor <;> intro h <;> linarith

-- Raising the standard potential from 7 to 13 preserves the activity ratio 5, not each activity.
private theorem shifted_standard_ratio :
    relativeActivity (7 + 6 * Real.log 5 - 12) 13 2 3 2 (-2) 3 /
      relativeActivity 7 13 2 3 2 (-2) 0 = 5 := by
  rw [relativeActivity_ratio_changeStandard _ _ 7 13, relativeActivity_standard, div_one]
  symm
  apply (electrochemicalPotential_eq_iff (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [electrochemicalPotential,
    MathlibExt.Biology.Biophysics.MembraneCable.electrochemicalPotential]
  ring

private theorem molality_coefficient : molalityActivityCoefficient (3 / 2) 2 1 = 3 / 4 := by
  norm_num [molalityActivityCoefficient]

-- With ideal activities, the coefficient is one wherever the measured solute is present,
-- including compositions where the second solute has zero molality.
private theorem ideal_molality : IsIdealDilute (0 : Fin 2) (fun m ↦ m 0 / 2) 2 := by
  unfold IsIdealDilute
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with m hm
  simp [molalityActivityCoefficient, hm.1.ne']

open Filter Topology

-- This activity gives coefficient one when both solutes are present. On the face `(x, 0)`
-- it gives coefficient two for every `x > 0`, so it does not have the ideal-dilute limit.
private theorem absent_cosolute_detected :
    ¬ IsIdealDilute (0 : Fin 2) (fun m ↦ if m 1 = 0 then 2 * m 0 else m 0) 1 := by
  intro h
  let face (x : ℝ) (j : Fin 2) : ℝ := if j = 0 then x else 0
  have path : Tendsto face (𝓝[>] (0 : ℝ))
      (𝓝[{m | 0 < m 0 ∧ ∀ j, 0 ≤ m j}] (0 : Fin 2 → ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_pi_nhds.mpr
      intro j
      by_cases hj : j = 0
      · simp only [face, hj, ite_true, Pi.zero_apply]
        exact nhdsWithin_le_nhds
      · simp [face, hj]
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact ⟨by simpa [face] using hx, fun j ↦ by by_cases hj : j = 0 <;> simp [face, hj, hx.le]⟩
  have limits := tendsto_nhds_unique_of_eventuallyEq (h.comp path)
    (tendsto_const_nhds (x := (2 : ℝ))) (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp [face, molalityActivityCoefficient, hx.ne'])
  norm_num at limits

-- At positive concentration and reference concentration, the membrane convention uses
-- the shifted standard potential; the reference concentration need not be numerically one.
private theorem membrane_concentration_bridge (μ₀ R T F φ : ℝ) (z : ℤ) {c c₀ : ℝ}
    (hc : 0 < c) (hc₀ : 0 < c₀) :
    electrochemicalPotential μ₀ R T F z φ (c / c₀) =
      MathlibExt.Biology.Biophysics.MembraneCable.electrochemicalPotential R T z F
        (μ₀ - R * T * Real.log c₀) c φ :=
  electrochemicalPotential_concentration_ratio μ₀ R T F z φ hc hc₀

end Domains.Chemistry.Thermodynamics.RelativeActivityPotential.Tests
