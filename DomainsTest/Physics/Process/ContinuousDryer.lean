/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.Process.ContinuousDryer
import Mathlib.Tactic.NormNum

/-!
# Continuous dryer checks

Compute the water transfer and the pressure formula directly from concrete flow and mole data.
The two gas samples have different temperatures and volumes; each uses a common temperature
and volume for both species. A separate client checks both parts of the public theorem.
-/

open Chemistry.Thermodynamics (idealGasP)
open Engineering.HumidityRatio (humidityRatio)
open Engineering.Process.Drying

-- Four mass flows balance, with four units of water transferred from the solid to the air.
example : (8 : ℝ) + 0 = 4 + 4 ∧
    4 * (dryBasis 8 4 - dryBasis 4 4) = 4 ∧
    6 * (humidityRatio 4 6 - humidityRatio 0 6) = 4 := by
  norm_num [dryBasis, humidityRatio]

-- Equal solid moisture at the two ports and no change in actual vapor flow: zero transfer.
example : (4 : ℝ) + 2 = 4 + 2 ∧
    4 * (dryBasis 4 4 - dryBasis 4 4) = 0 ∧
    6 * (humidityRatio 2 6 - humidityRatio 2 6) = 0 := by
  norm_num [dryBasis, humidityRatio]

-- Inlet: a sample with no vapor has zero humidity, and its total pressure is all dry air.
example : idealGasP 0 2 3 2 = 0 ∧ idealGasP 2 2 3 2 = 6 ∧
    humidityRatio (0 * 2) (2 * 3) = 0 ∧ ((2 : ℝ) / 3) * 0 / (6 - 0) = 0 := by
  norm_num [idealGasP, humidityRatio]

-- Outlet: two moles of each species give equal partial pressures. The masses are 4 and 6.
example : idealGasP 2 2 2 1 = 8 ∧ (8 : ℝ) + 8 = 16 ∧
    humidityRatio (2 * 2) (2 * 3) = 2 / 3 ∧ ((2 : ℝ) / 3) * 8 / (16 - 8) = 2 / 3 := by
  norm_num [idealGasP, humidityRatio]

-- Apply the balance and the humidity part independently, using the same data as above.
example : 4 * (dryBasis 8 4 - dryBasis 4 4) = 6 * (humidityRatio 4 6 - humidityRatio 0 6) ∧
    humidityRatio (0 * 2) (2 * 3) = (2 / 3) * 0 / (6 - 0) ∧
    humidityRatio (2 * 2) (2 * 3) = (2 / 3) * 8 / (16 - 8) := by
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_dryer_water_balance_and_humidity_ratio.1
    all_goals norm_num [dryBasis]
  · apply continuous_dryer_water_balance_and_humidity_ratio.2 (V := 2) (T := 3) (R := 2) (pa := 6)
    all_goals norm_num [idealGasP]
  · apply continuous_dryer_water_balance_and_humidity_ratio.2 (V := 1) (T := 2) (R := 2) (pa := 8)
    all_goals norm_num [idealGasP]
