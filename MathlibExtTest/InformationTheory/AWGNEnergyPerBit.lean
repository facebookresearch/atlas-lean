/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AWGNEnergyPerBit

open Filter Topology MathlibExt.InformationTheory.AWGNCapacityValue
open MathlibExt.InformationTheory.EnergyPerBit

-- With noise variance 1/2, N₀ is one, so no factor of two survives in the energy per bit.
example : Tendsto (fun P : ℝ => P / (awgnCapacity P (1 / 2)).toReal) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  convert normalized_low_power_limit (1 / 2) (by norm_num) using 1
  norm_num
