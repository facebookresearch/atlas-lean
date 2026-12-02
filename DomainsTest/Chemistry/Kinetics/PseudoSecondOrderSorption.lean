/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.PseudoSecondOrderSorption

/-!
# Checks for the Ho–McKay batch sorption model

Take `q_e = 4` and `k₂ = 1/2`. The half-time is `1/2`, the initial rate is `8`, and the
linear plot has slope `1/4` and intercept `1/8`. At time `1` the uptake is `8/3`, so the
remaining capacity is `4/3` and the ODE gives the rate `8/9`. The negative-time checks
exercise the total formula separately from these physical predictions.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.PseudoSecondOrderSorption

private theorem batch_start : psoUptake 4 (1 / 2) 0 = 0 := by
  norm_num [psoUptake]

private theorem batch_half_time : psoUptake 4 (1 / 2) (1 / 2) = 2 := by
  norm_num [psoUptake]

private theorem batch_linear_plot : 1 / psoUptake 4 (1 / 2) 1 = 3 / 8 := by
  norm_num [psoUptake]

private theorem batch_linear_plot_converse {q : ℝ} (hq : q ≠ 0) (hp : 1 / q = 3 / 8) :
    q = 8 / 3 := by
  have h := psoUptake_eq_iff_linearPlot (q := q) (q_e := 4) (k₂ := 1 / 2) (t := 1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [psoUptake] at h
  exact h.mpr ⟨hq, by simpa only [one_div] using hp⟩

private theorem batch_parameter_recovery {q_e k₂ : ℝ} (hs : 1 / 4 = 1 / q_e)
    (hi : 1 / 8 = 1 / (k₂ * q_e ^ 2)) : q_e = 4 ∧ k₂ = 1 / 2 := by
  have h := (pso_parameters_iff (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 8)).mp ⟨hs, hi⟩
  norm_num at h
  exact h

private theorem batch_initial_rate : HasDerivAt (psoUptake 4 (1 / 2)) 8 0 := by
  convert hasDerivAt_psoUptake_zero 4 (1 / 2) using 1
  norm_num

private theorem batch_rate_at_one : HasDerivAt (psoUptake 4 (1 / 2)) (8 / 9) 1 := by
  convert hasDerivAt_psoUptake (q_e := 4) (k₂ := 1 / 2) (t := 1) (by norm_num) using 1
  norm_num [psoUptake]

-- Clamp the trajectory to zero before the experiment starts; this introduces a corner at zero.
private noncomputable def batchFromRest (t : ℝ) : ℝ :=
  if 0 ≤ t then psoUptake 4 (1 / 2) t else 0

private theorem batchFromRest_eqOn : Set.EqOn batchFromRest (psoUptake 4 (1 / 2)) (Set.Ici 0) :=
  fun _ ht ↦ ite_eq_left ht

private theorem batchFromRest_ode (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt batchFromRest (1 / 2 * (4 - batchFromRest t) ^ 2) (Set.Ici 0) t := by
  rw [batchFromRest_eqOn ht]
  have hd := hasDerivAt_psoUptake (q_e := 4) (k₂ := 1 / 2) (t := t) (by positivity)
  exact hd.hasDerivWithinAt.congr_of_mem batchFromRest_eqOn ht

-- The one-sided theorem identifies this trajectory at every physical time, not just at zero.
private theorem batchFromRest_unique (t : ℝ) (ht : 0 ≤ t) :
    batchFromRest t = psoUptake 4 (1 / 2) t := by
  refine psoUptake_unique (by norm_num) (by norm_num) (by simp [batchFromRest]) ?_
    batchFromRest_ode t ht
  intro x hx
  rw [batchFromRest_eqOn hx]
  exact (psoUptake_bounds (by norm_num) (by norm_num) hx).2

private theorem batchFromRest_right : HasDerivWithinAt batchFromRest 8 (Set.Ici 0) 0 :=
  batch_initial_rate.hasDerivWithinAt.congr_of_mem batchFromRest_eqOn le_rfl

private theorem batchFromRest_left : HasDerivWithinAt batchFromRest 0 (Set.Iic 0) 0 := by
  apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ le_rfl
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [batchFromRest]
  · exact ite_eq_right hx.not_ge

-- A two-sided ODE hypothesis would exclude this solution: it would force `8 = 0`.
private theorem batchFromRest_not_differentiableAt : ¬ DifferentiableAt ℝ batchFromRest 0 := by
  intro h
  have hr := (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (batchFromRest_right.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hl := (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (batchFromRest_left.derivWithin (uniqueDiffWithinAt_Iic 0))
  exact (by norm_num : (8 : ℝ) ≠ 0) (hr.symm.trans hl)

private theorem total_formula_at_pole : psoUptake 4 (1 / 2) (-(1 / 2)) = 0 := by
  norm_num [psoUptake]

private theorem total_formula_before_pole : HasDerivAt (psoUptake 4 (1 / 2)) 8 (-1) := by
  convert hasDerivAt_psoUptake (q_e := 4) (k₂ := 1 / 2) (t := -1) (by norm_num) using 1
  norm_num [psoUptake]

end Domains.Chemistry.Kinetics.PseudoSecondOrderSorption
