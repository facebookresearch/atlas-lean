/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Physisorption.CriticalPoreDiameter

/-!
# Exact checks for the critical pore diameter

With `σ = 1`, `T_c = 400`, and `T = 300`, the physical diameter is `16`, the temperature
slope is `4 / 25`, and diameter `16` inverts to exactly `300`. The tests compare narrower and
wider pores (`15` and `17`), vary each physical parameter separately, and distinguish `T = 0`
(diameter `4`) from `T = T_c` (the total formula's nonphysical zero).
-/

@[expose] public section

namespace Domains.Chemistry.Physisorption.CriticalPoreDiameter

private theorem diameter_at_three_hundred : criticalPoreDiameter 1 400 300 = 16 := by
  norm_num [criticalPoreDiameter]

private theorem endpoints :
    criticalPoreDiameter 1 400 0 = 4 ∧ criticalPoreDiameter 1 400 400 = 0 := by
  constructor
  · norm_num [criticalPoreDiameter]
  · rw [criticalPoreDiameter_eq_reduced 1 (by norm_num : (400 : ℝ) ≠ 0)]
    norm_num

private theorem narrower_and_wider :
    15 < criticalPoreDiameter 1 400 300 ∧ criticalPoreDiameter 1 400 300 < 17 := by
  obtain ⟨h₁, _⟩ := criticalPoreDiameter_threshold_iff 15 1 (by norm_num : (300 : ℝ) < 400)
  obtain ⟨_, h₂⟩ := criticalPoreDiameter_threshold_iff 17 1 (by norm_num : (300 : ℝ) < 400)
  exact ⟨h₁.mpr (by norm_num), h₂.mpr (by norm_num)⟩

private theorem increasing_temperature :
    criticalPoreDiameter 1 400 200 < criticalPoreDiameter 1 400 300 :=
  criticalPoreDiameter_strictMonoOn_Ioo (by norm_num) (by norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)

private theorem increasing_critical_temperature :
    criticalPoreDiameter 1 500 300 < criticalPoreDiameter 1 400 300 :=
  criticalPoreDiameter_strictAntiOn_criticalTemp (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Ioi]) (by norm_num [Set.mem_Ioi]) (by norm_num)

private theorem increasing_molecular_diameter :
    criticalPoreDiameter 1 400 300 < criticalPoreDiameter 2 400 300 :=
  criticalPoreDiameter_strictMono_sigma (by norm_num) (by norm_num) (by norm_num)

private theorem slope_at_three_hundred : HasDerivAt (criticalPoreDiameter 1 400) (4 / 25) 300 := by
  convert hasDerivAt_criticalPoreDiameter 1 400 (by norm_num : (300 : ℝ) ≠ 400) using 1
  norm_num

private theorem recover_temperature (T : ℝ) (hT : T < 400) :
    criticalPoreDiameter 1 400 T = 16 ↔ T = 300 := by
  have h := criticalPoreDiameter_eq_iff (σ := 1) (D := 16) (by norm_num) (by norm_num) hT
    (by norm_num)
  norm_num at h
  exact h

private theorem inverse_round_trip : criticalPoreDiameter 1 400 (400 * (1 - 4 / 16)) = 16 := by
  simpa only [mul_one] using criticalPoreDiameter_temperature (σ := 1) (T_c := 400) (D := 16)
    (by norm_num) (by norm_num) (by norm_num)

end Domains.Chemistry.Physisorption.CriticalPoreDiameter
