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

private theorem batch_unique_at_one {q : ℝ → ℝ} (h₀ : q 0 = 0) (hsub : ∀ t ≥ 0, q t < 4)
    (hode : ∀ t ≥ 0, HasDerivAt q (1 / 2 * (4 - q t) ^ 2) t) : q 1 = 8 / 3 := by
  rw [psoUptake_unique (by norm_num) (by norm_num) h₀ hsub hode 1 (by norm_num)]
  norm_num [psoUptake]

private theorem total_formula_at_pole : psoUptake 4 (1 / 2) (-(1 / 2)) = 0 := by
  norm_num [psoUptake]

private theorem total_formula_before_pole : HasDerivAt (psoUptake 4 (1 / 2)) 8 (-1) := by
  convert hasDerivAt_psoUptake (q_e := 4) (k₂ := 1 / 2) (t := -1) (by norm_num) using 1
  norm_num [psoUptake]

end Domains.Chemistry.Kinetics.PseudoSecondOrderSorption
