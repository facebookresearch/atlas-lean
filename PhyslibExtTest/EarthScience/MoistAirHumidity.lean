/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.EarthScience.MoistAirHumidity
import PhyslibExt.EarthScience.SaturationPressure
import Mathlib.Tactic.NormNum

open EarthScience.MoistAir
open Engineering.HumidityRatio (humidityRatio)

-- In dry air the true and virtual temperatures coincide, and both vapour ratios vanish.
example : humidityRatio 0 (1 / 30 : ℝ) = 0 ∧ specificHumidity (1 / 30) 0 = 0 ∧
    virtualTemperature 300 (1 / 2) 0 = 300 := by
  norm_num [humidityRatio, specificHumidity, virtualTemperature]

-- With Rd/Rv = 1/2 and e/p = 1/5, r = 1/8 while q = 1/9; the densities add to 3/100.
example :
    let ρd : ℝ := (10 - 2) / 300
    let ρv : ℝ := 2 / (2 * 300)
    let r := humidityRatio ρv ρd
    let Tv := virtualTemperature 300 (1 / 2) r
    r = 1 / 8 ∧ specificHumidity ρd ρv = 1 / 9 ∧ Tv = 1000 / 3 ∧ ρd + ρv = 10 / Tv := by
  norm_num [humidityRatio, specificHumidity, virtualTemperature]

-- At the reference temperature the linked Clausius–Clapeyron law returns its reference pressure.
example :
    let es := fun T : ℝ => 2 * Real.exp ((1 / 2) * (1 / 300 - 1 / T))
    saturationMixingRatio es 1 2 300 10 = 1 / 8 ∧
      saturationSpecificHumidity es 1 2 300 10 = 1 / 9 := by
  intro es
  have hMono : StrictMonoOn es (Set.Ioi 0) :=
    EarthScience.saturation_pressure_strictMono (T0 := 300) (es0 := 2) (L := 1) (Rv := 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hes : es 300 = 2 := by norm_num [es]
  have h := saturationRatios_eq es hMono (Rd := 1) (Rv := 2) (T := 300) (p := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hes]) (by norm_num [hes])
  norm_num [hes] at h
  exact h
