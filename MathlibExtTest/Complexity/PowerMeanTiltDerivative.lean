/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PowerMeanTiltDerivative
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset Real Filter
open scoped BigOperators Topology

example (x : Fin 2 → ℝ) (pos : ∀ i, 0 < x i) :=
  (power_mean_tilt_derivative (fun _ : Fin 2 => (1/2:ℝ)) x (by norm_num)
    (by norm_num [Fin.sum_univ_two]) pos).1 2 (by norm_num)

-- Constant scores: the logarithmic power mean has zero derivative at every positive order.
example (p : ℝ) (pp : 0 < p) :
    HasDerivAt (fun t => log ((∑ _i : Fin 2, (1 / 2 : ℝ) * (3 : ℝ) ^ t) ^ (1 / t))) 0 p := by
  have h := (power_mean_tilt_derivative (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 3) (by norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num)).1 p pp
  have h0 := h.2.2.mpr (fun _ _ => rfl)
  have d := h.1
  rw [h0, zero_div] at d
  exact d

-- Weights `(1/3, 2/3)` and scores `(1, 2)`: the derivative at `p = 1` is
-- `(4/5) log 2 - log (5/3)`.
example : HasDerivAt
    (fun t : ℝ => log ((∑ i : Fin 2, ![(1 / 3 : ℝ), 2 / 3] i * ![(1 : ℝ), 2] i ^ t) ^ (1 / t)))
    (4 / 5 * log 2 - log (5 / 3)) 1 := by
  have h := ((power_mean_tilt_derivative ![1 / 3, 2 / 3] ![(1 : ℝ), 2]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (by intro i; fin_cases i <;> norm_num)).1 1 one_pos).1
  convert h using 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, rpow_one]
  norm_num
  rw [show (6 / 5 : ℝ) = 2 * 3 / 5 by norm_num, log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  ring

-- The same power means tend to the largest score `2`.
example :
    Tendsto (fun p : ℝ => (∑ i : Fin 2, ![(1 / 3 : ℝ), 2 / 3] i * ![(1 : ℝ), 2] i ^ p) ^ (1 / p))
      atTop (𝓝 2) := by
  have h := (power_mean_tilt_derivative ![1 / 3, 2 / 3] ![(1 : ℝ), 2]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (by intro i; fin_cases i <;> norm_num)).2 1 (by intro i; fin_cases i <;> norm_num)
  simpa using h
