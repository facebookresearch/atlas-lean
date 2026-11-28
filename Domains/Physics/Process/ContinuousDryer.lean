/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.Thermodynamics.FirstLaw
public import PhyslibExt.Engineering.HumidityRatio
public import PhyslibExt.Engineering.Process.Drying

import Mathlib.Tactic.Linarith

/-!
# Continuous dryer water balance and humidity ratio

The steady water balance of a continuous dryer does not require an ideal-gas model. The
separate humidity formula applies to a sample of dry air and water vapor at either port if
both components obey the ideal-gas law at the same positive volume, temperature, and gas
constant. It also assumes Dalton's law `P = pa + pv`, positive molar masses for both
components, and `0 ≤ pv < P`.
All quantities are real numbers in consistent units. The mass flows use the same time basis,
as must any latent and sensible duties in a separate open-system energy balance. Neither
that energy balance nor a drying kinetics law is stated here.

## References

- Gerald Recktenwald, *Gas Vapor Mixtures and Air-Conditioning*, ME 322 lecture slides,
  Portland State University, March 13, 2007, printed pp. 3–5 (Dalton's law, the component
  ideal-gas laws, and the humidity ratio, using `0.622` as a rounded molar-mass ratio).
  <https://web.cecs.pdx.edu/~gerry/class/ME322/notes/pdf/ME322_GasVaporAC_slides.pdf>
-/

public section

namespace Engineering.Process.Drying

open Chemistry.Thermodynamics (idealGasP)
open Engineering.HumidityRatio (humidityRatio vaporMass_eq_humidityRatio_mul)

/-- **Continuous dryer water balance and humidity ratio.** Two independently applicable claims:

* In a steady dryer the same dry-solids flow `ms > 0` and dry-air flow `G > 0` enter and leave.
  Let `Xin ≥ Xout ≥ 0` be the solid water flows divided by `ms`, and `Yin`, `Yout` the nonnegative
  vapor flows divided by `G`. With no accumulation, production, or other water stream, the sum
  of solid water and vapor flows entering equals the sum leaving, on a common time basis.
  Then `ms * (Xin - Xout) = G * (Yout - Yin)`.
* In a sample of dry air and water vapor, let `na`, `nv` denote their molar amounts and take
  positive molar masses `Mair`, `Mwater`. Assume both components obey `p * V = n * R * T` at the
  same positive `V`, `T`, and `R`, and Dalton's law `P = pa + pv` for their partial pressures.
  For `0 ≤ pv < P` (hence `P > 0`), the humidity ratio of masses `nv * Mwater` and `na * Mair`
  equals `(Mwater / Mair) * pv / (P - pv)`. This allows `pv = 0` but excludes zero dry-air
  pressure. The pressure formula uses the exact molar-mass ratio; `0.622` is a rounded value,
  not an equality asserted here.

The pressure formula follows Gerald Recktenwald, *Gas Vapor Mixtures and Air-Conditioning*,
ME 322 lecture slides (Portland State University, 2007), printed pp. 3–5. -/
theorem continuous_dryer_water_balance_and_humidity_ratio :
    (∀ {ms G solidWaterIn solidWaterOut vaporIn vaporOut : ℝ},
      0 < ms → 0 < G → 0 ≤ dryBasis solidWaterOut ms →
      dryBasis solidWaterOut ms ≤ dryBasis solidWaterIn ms → 0 ≤ vaporIn → 0 ≤ vaporOut →
      solidWaterIn + vaporIn = solidWaterOut + vaporOut →
      ms * (dryBasis solidWaterIn ms - dryBasis solidWaterOut ms) =
        G * (humidityRatio vaporOut G - humidityRatio vaporIn G)) ∧
    (∀ {nv na Mwater Mair V T R P pv pa : ℝ},
      0 < Mwater → 0 < Mair → 0 < V → 0 < T → 0 < R → 0 ≤ pv → pv < P →
      P = pa + pv → pv = idealGasP nv R T V → pa = idealGasP na R T V →
      humidityRatio (nv * Mwater) (na * Mair) = (Mwater / Mair) * pv / (P - pv)) := by
  constructor
  · intro ms G solidWaterIn solidWaterOut vaporIn vaporOut hms hG _hXout _hXorder
      _hVaporIn _hVaporOut hWater
    have hSolid (w : ℝ) : ms * dryBasis w ms = w := by
      rw [dryBasis, mul_comm, div_mul_cancel₀ _ hms.ne']
    have hVapor (w : ℝ) : G * humidityRatio w G = w :=
      (mul_comm _ _).trans (vaporMass_eq_humidityRatio_mul hG).symm
    simp only [mul_sub, hSolid, hVapor]
    linarith only [hWater]
  · intro nv na Mwater Mair V T R P pv pa _hMwater _hMair hV hT hR _hpv _hlt hDalton hv ha
    have hDryPressure : P - pv = pa := by rw [hDalton, add_sub_cancel_right]
    rw [mul_div_assoc, hDryPressure, hv, ha]
    simp only [humidityRatio, idealGasP, div_div_div_cancel_right₀ hV.ne',
      mul_div_mul_right _ _ hT.ne', mul_div_mul_right _ _ hR.ne']
    rw [mul_div_mul_comm, mul_comm (nv / na)]

end Engineering.Process.Drying
