/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.WeightedOrbitRecurrence
import Mathlib.Tactic.NormNum

open Filter Topology

private noncomputable def gain : Bool → ℝ
  | false => 2
  | true => 1 / 8

private noncomputable def bound : Bool → ℝ
  | false => 4
  | true => 1

private noncomputable def state (k : ℕ) (i : Bool) : ℝ := bound i * (1 / 2 : ℝ) ^ k

private theorem gain_nonneg (i : Bool) : 0 ≤ gain i := by
  cases i <;> norm_num [gain]

private theorem bound_nonneg (i : Bool) : 0 ≤ bound i := by
  cases i <;> norm_num [bound]

private theorem compare_step (i : Bool) : gain i * bound (!i) = (1 / 2 : ℝ) * bound i := by
  cases i <;> norm_num [gain, bound]

-- The orbit gain contracts over two steps, but errors see different prefix gains.
example : 1 < gain false ∧ orbitGainProduct Bool.not gain 2 false = 1 / 4 ∧
    orbitErrorResponse Bool.not gain 2 false = 3 ∧ orbitErrorResponse Bool.not gain 2 true = 9 / 8 := by
  norm_num [gain]

example (i : Bool) : Tendsto (fun k ↦ state k i) atTop (𝓝 0) := by
  refine tendsto_zero_of_weighted_orbit_envelope Bool.not gain bound state (fun _ _ ↦ 0)
    gain_nonneg ?_ ?_ (fun _ ↦ tendsto_const_nhds) i ?_
  · intro k j
    have h : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    rw [state, abs_of_nonneg (mul_nonneg (bound_nonneg j) h)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) (n := k)) (bound_nonneg j)
  · intro k j
    have h : 0 ≤ state (k + 1) j := mul_nonneg (bound_nonneg j) (by positivity)
    have h' : 0 ≤ state k (!j) := mul_nonneg (bound_nonneg (!j)) (by positivity)
    rw [abs_of_nonneg h, abs_of_nonneg h', abs_zero, add_zero, state, state, pow_succ]
    refine le_of_eq ?_
    calc
      _ = ((1 / 2 : ℝ) * bound j) * (1 / 2 : ℝ) ^ k := by ring
      _ = (gain j * bound (!j)) * (1 / 2 : ℝ) ^ k := by rw [compare_step]
      _ = _ := mul_assoc _ _ _
  · exact tendsto_zero_weighted_orbit_envelope_of_comparison Bool.not gain bound gain_nonneg
      bound_nonneg (ρ := 1 / 2) (by norm_num) (by norm_num) (fun j ↦ (compare_step j).le) i
