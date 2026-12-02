/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Physisorption.GurvichRule
import Mathlib.Tactic.NormNum.Inv

/-!
# Numerical checks for the Gurvich rule

Take an illustrative bulk liquid molar volume of 35 cm³/mol and a total uptake of 1/50 mol.
These are exact arithmetic examples, not measured liquid properties. Their interpretation as
pore volumes assumes bulk-density filling and a suitable plateau, not just positive inputs.
-/

@[expose] public section

namespace Domains.Chemistry.Physisorption.GurvichRule

-- 1/50 mol at 35 cm³/mol gives 0.70 cm³ of liquid.
private theorem total_volume_example : gurvichPoreVolume (1 / 50) 35 = 7 / 10 := by
  norm_num [gurvichPoreVolume]

-- The same sample weighs 2 g: 0.70 cm³ total corresponds to 0.35 cm³/g.
private theorem specific_volume_example : gurvichPoreVolume ((1 / 50) / 2) 35 = 7 / 20 := by
  rw [gurvichPoreVolume_per_mass _ _ (by norm_num : (0 : ℝ) < 2), total_volume_example]
  norm_num

-- Either nonzero factor is recoverable from the total volume.
private theorem uptake_round_trip_example : gurvichPoreVolume (1 / 50) 35 / 35 = 1 / 50 :=
  (uptake_eq_gurvichPoreVolume_div _ (by norm_num)).symm

private theorem molar_volume_round_trip_example : gurvichPoreVolume (1 / 50) 35 / (1 / 50) = 35 :=
  (molarVolume_eq_gurvichPoreVolume_div _ (by norm_num)).symm

-- Uptakes of 1/50 and 3/50 mol have the same 1:3 ratio as their estimated volumes.
private theorem common_liquid_ratio_example :
    gurvichPoreVolume (1 / 50) 35 / gurvichPoreVolume (3 / 50) 35 = 1 / 3 := by
  rw [gurvichPoreVolume_ratio _ (by norm_num) (by norm_num)]
  norm_num

-- 28 g/mol at 4/5 g/cm³ gives 35 cm³/mol; the mass uptake is 0.56 g.
private theorem density_conversion_example :
    gurvichPoreVolume (1 / 50) (gurvichMolarVolume 28 (4 / 5)) = 7 / 10 := by
  rw [gurvichPoreVolume_from_density]
  norm_num

-- Both compression and expansion by 7 cm³/mol deviate by 20% of the bulk estimate.
private theorem confinement_example (v : ℝ) (hv : v = 28 ∨ v = 42) :
    |(1 / 50) * v - gurvichPoreVolume (1 / 50) 35| / gurvichPoreVolume (1 / 50) 35 = 1 / 5 := by
  rw [gurvichPoreVolume_relative_deviation _ (by norm_num) (by norm_num)]
  rcases hv with rfl | rfl <;> norm_num

-- At zero uptake the two molar volumes cannot be distinguished by this conversion.
private theorem zero_uptake_example : gurvichPoreVolume 0 28 = gurvichPoreVolume 0 35 := by
  simp

end Domains.Chemistry.Physisorption.GurvichRule
