/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.EinsteinHeatCapacity

/-!
# Checks for the Einstein solid

The physical examples use `N = 1`, positive `ℏ, ω, k, T`, and a zero-point switch of zero or
one where needed. One boundary example instead checks the totalized formula at `x = 0`.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.EinsteinHeatCapacity

private theorem example_function_pos : 0 < einsteinFunction 2 := einsteinFunction_pos (by norm_num)

private theorem example_sinh : einsteinFunction 2 = (1 / Real.sinh 1) ^ 2 := by
  simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using
    einsteinFunction_eq_sinh (by norm_num : (2 : ℝ) ≠ 0)

private theorem example_increasing : einsteinHeatCapacity 1 1 1 1 1 < einsteinHeatCapacity 1 1 1 1 2 := by
  apply einsteinHeatCapacity_strictMonoOn (N := 1) (by decide) (by norm_num) (by norm_num)
    (by norm_num) <;> norm_num [Set.mem_Ioi]

private theorem example_bounds :
    0 < einsteinHeatCapacity 1 1 1 1 2 ∧ einsteinHeatCapacity 1 1 1 1 2 < 3 := by
  simpa using einsteinHeatCapacity_bounds (N := 1) (by decide) (ℏ := 1) (ω := 1) (k := 1)
    (T := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem example_zero : einsteinFunction 0 = 0 := by simp [einsteinFunction]

private theorem example_zero_point :
    deriv (einsteinMeanEnergy 1 1 1 1 0) 2 = deriv (einsteinMeanEnergy 1 1 1 1 1) 2 := by
  have h (ε₀ : ℝ) := (hasDerivAt_einsteinMeanEnergy 1 (ℏ := 1) (ω := 1) (k := 1) (T := 2)
    ε₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).deriv
  exact (h 0).trans (h 1).symm

private theorem example_partition : oscillatorPartition 1 0 1 = 1 / (1 - Real.exp (-1)) := by
  simpa [oscillatorPartition] using (hasSum_oscillatorWeights 0 (Δ := 1) (β := 1)
    (by norm_num) (by norm_num)).tsum_eq

private theorem example_hot : Filter.Tendsto (einsteinHeatCapacity 1 1 1 1) Filter.atTop
    (nhds 3) := by
  simpa using tendsto_einsteinHeatCapacity_atTop 1 (ℏ := 1) (ω := 1) (k := 1)
    (by norm_num) (by norm_num) (by norm_num)

private theorem example_cold : Filter.Tendsto (fun T => einsteinHeatCapacity 1 1 1 1 T / T ^ 3)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_einsteinHeatCapacity_div_pow 1 3 (by norm_num) (by norm_num) (by norm_num)

end Domains.Chemistry.Thermodynamics.EinsteinHeatCapacity
