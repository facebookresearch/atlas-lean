/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.DeliverableAdsorptionCapacity
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Checks for deliverable adsorption capacity

The Henry formula holds for all real coefficients and endpoints; a physical isothermal cycle has
positive temperature, `0 ≤ p_min < p_max`, and one uptake basis. At `(9,2)` to `(2,4)`, heating
adds `1/2` unit for uptake `p/T`. A discharge at temperature `1` with uptake `p²` delivers `65`
and `15` units over the stages `9 → 4 → 1`. For `0 < qₘ` and pressures `9 → 1`, the Langmuir
maximum over `b > 0` is `qₘ / 2`, attained exactly at `1/3`.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.DeliverableAdsorptionCapacity

/-- For a Henry isotherm of slope `k`, the total real difference factors as `k (p_max - p_min)`.
No signs are required for this identity; the physical increasing case has `k > 0`. -/
private theorem henry_linear_test (k p_max p_min T : ℝ) :
    isothermalDeliverableCapacity (fun p _ => k * p) p_max p_min T = k * (p_max - p_min) :=
  (mul_sub ..).symm

/-- With the same uptake law `p/T` at both endpoints, discharge at `4` rather than `2` raises
the capacity from `7/2` to `4`. All pressures and temperatures here are positive. -/
private theorem heated_discharge_test :
    isothermalDeliverableCapacity (· / ·) 9 2 2 = 7 / 2 ∧
      swingDeliverableCapacity (· / ·) 9 2 2 4 - isothermalDeliverableCapacity (· / ·) 9 2 2 =
        1 / 2 := by
  norm_num [isothermalDeliverableCapacity, swingDeliverableCapacity]

/-- For the quadratic isotherm at temperature `1`, the stages `9 → 4` and `4 → 1` deliver `65`
and `15` units. Their sum is exactly the capacity from `9` to `1`. -/
private theorem pressure_stages_test :
    isothermalDeliverableCapacity (fun p _ => p ^ 2) 9 4 1 = 65 ∧
      isothermalDeliverableCapacity (fun p _ => p ^ 2) 4 1 1 = 15 ∧
      isothermalDeliverableCapacity (fun p _ => p ^ 2) 9 1 1 = 65 + 15 := by
  rw [isothermalDeliverableCapacity_add_stages (fun p _ => p ^ 2) 9 4 1 1]
  norm_num [isothermalDeliverableCapacity, swingDeliverableCapacity]

/-- At positive pressures `9` and `1`, every positive site capacity gives `qₘ / 2` at `b = 1/3`.
For every `b > 0`, capacity is at most this value, with equality exactly at `1/3`; this claim
concerns the positive-affinity single-site model, not its extension to all reals. -/
private theorem nine_to_one_langmuir_test {qₘ b : ℝ} (hm : 0 < qₘ) (hb : 0 < b) :
    langmuirDeliverableCapacity qₘ (1 / 3) 9 1 = qₘ / 2 ∧
      langmuirDeliverableCapacity qₘ b 9 1 ≤ qₘ / 2 ∧
      (langmuirDeliverableCapacity qₘ b 9 1 = qₘ / 2 ↔ b = 1 / 3) := by
  have h := langmuirDeliverableCapacity_sharp_bound hm (p_max := 9) (p_min := 1)
    (by norm_num) (by norm_num) hb
  have hval : qₘ * 2 / 4 = qₘ / 2 := by ring
  norm_num at h
  rw [hval] at h
  refine ⟨?_, h⟩
  norm_num [langmuirDeliverableCapacity, LangmuirIsotherm.langmuirLoading,
    LangmuirIsotherm.langmuirCoverage]
  ring

end Domains.Chemistry.Adsorption.DeliverableAdsorptionCapacity
