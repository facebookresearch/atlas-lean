/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Units.NetCapacityFactor
import PhyslibExt.Units.GrossNetElectricityGeneration
import Mathlib.Tactic.NormNum

/-!
# Net capacity factor examples

## i. Overview

Use MWh, MW and hours. Check that the numerator accounts for station service and that
neither negative generation nor a ratio above one is clipped.
-/

open Units.EngineeringQuantities WantedExt.Physics

example : netCapacityFactor (grossNetElectricityGeneration ⟨14⟩ ⟨2⟩).val ⟨8⟩ ⟨3⟩
    (by norm_num) (by norm_num) = 1 / 2 := by
  change ((14 : ℝ) - 2) / (8 * 3) = 1 / 2
  norm_num

example : netCapacityFactor ⟨-1⟩ ⟨2⟩ ⟨3⟩ (by norm_num) (by norm_num) = -1 / 6 := by
  change (-1 : ℝ) / (2 * 3) = -1 / 6
  norm_num

example : netCapacityFactor ⟨7⟩ ⟨2⟩ ⟨3⟩ (by norm_num) (by norm_num) = 7 / 6 := by
  change (7 : ℝ) / (2 * 3) = 7 / 6
  norm_num
