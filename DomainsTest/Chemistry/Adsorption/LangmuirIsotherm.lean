/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Adsorption.LangmuirIsotherm

/-!
# Checks for the single-site Langmuir isotherm

With affinity `b = 2`, capacity `qₘ = 5`, and physical pressures `P ≥ 0`, the tests compute
zero uptake at zero, half coverage at `P = 1 / 2`, and coverage `6 / 7` at `P = 3`. They check
recovery of pressure `3` from that fraction, strict growth from pressure `1 / 2` to `3`, and
pressure derivatives `2` and `10` at zero and `10 / 49` for loading at `3`. At `P = -1`, outside
the physical domain, the total extension gives coverage `2`, not an occupied fraction. For `b = 2`
the reciprocal-parameter bridge also recovers loading `30 / 7` at `P = 3` and zero coverage at
the nonphysical pole `P = -1 / 2`. The bridge fails for `b = 0`, `P = 1`.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.LangmuirIsotherm

private theorem zero_pressure : langmuirCoverage 2 0 = 0 ∧ langmuirLoading 5 2 0 = 0 := by
  norm_num [langmuirLoading, langmuirCoverage]

private theorem half_pressure :
    langmuirCoverage 2 (1 / 2) = 1 / 2 ∧ langmuirLoading 5 2 (1 / 2) = 5 / 2 := by
  norm_num [langmuirLoading, langmuirCoverage]

private theorem pressure_three : langmuirCoverage 2 3 = 6 / 7 ∧ langmuirLoading 5 2 3 = 30 / 7 := by
  norm_num [langmuirLoading, langmuirCoverage]

-- Recover the input pressure from its computed fraction; then solve for an unknown pressure.
private theorem pressure_round_trip :
    langmuirCoverage 2 3 / (2 * (1 - langmuirCoverage 2 3)) = 3 := by
  rw [pressure_three.1]
  norm_num

private theorem recover_three {P : ℝ} (hP : 0 ≤ P) : langmuirCoverage 2 P = 6 / 7 ↔ P = 3 := by
  rw [eq_comm (a := langmuirCoverage 2 P), langmuirCoverage_eq_iff_pressure (by norm_num) hP
    (by norm_num [Set.mem_Ico])]
  norm_num

private theorem increasing_loading : langmuirLoading 5 2 (1 / 2) < langmuirLoading 5 2 3 :=
  langmuirLoading_strictMonoOn (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Ici]) (by norm_num [Set.mem_Ici]) (by norm_num)

private theorem initial_slopes :
    HasDerivAt (langmuirCoverage 2) 2 0 ∧ HasDerivAt (langmuirLoading 5 2) 10 0 := by
  refine ⟨hasDerivAt_langmuirCoverage_zero 2, ?_⟩
  simpa only [show (5 : ℝ) * 2 = 10 by norm_num] using hasDerivAt_langmuirLoading_zero 5 2

private theorem slope_at_three : HasDerivAt (langmuirLoading 5 2) (10 / 49) 3 := by
  convert hasDerivAt_langmuirLoading 5 (b := 2) (P := 3) (by norm_num) (by norm_num) using 1
  norm_num

private theorem outside_physical_domain : langmuirCoverage 2 (-1) = 2 := by
  norm_num [langmuirCoverage]

open MathlibExt.Biology.Dynamics.MichaelisMenten

private theorem loading_via_reciprocal : langmuirLoading 5 2 3 = 30 / 7 := by
  rw [langmuirLoading_eq_mmRate 5 (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [mmRate]

private theorem coverage_at_common_pole : langmuirCoverage 2 (-(1 / 2)) = 0 := by
  rw [langmuirCoverage_eq_mmRate (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [mmRate]

private theorem zero_affinity_is_not_a_bridge : langmuirCoverage 0 1 ≠ mmRate 1 (1 / 0) 1 := by
  norm_num [langmuirCoverage, mmRate]

end Domains.Chemistry.Adsorption.LangmuirIsotherm
