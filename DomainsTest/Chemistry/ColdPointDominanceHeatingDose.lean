/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ColdPointDominanceHeatingDose
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Tests for cold-point dominance and Newton heating dose

Exercise `Domains.Chemistry.coldPointDominance_heatingDose` on constant histories at 70 and 80,
with reference temperature 60, `z`-value 10, decimal reduction time 2, initial count 100 and
elapsed time 2. Their F-values are 20 and 200. Also test genuine Newton heating from 20 toward
100 with heating constant 2, across negative and positive times and at positive elapsed time.

Source: Aparna Kuna, "Thermal Death Time Curves", in _Principles of the Food Processing &
Preservation_, §§6.4, 6.6 and 6.8: decimal reduction time at a fixed temperature,
its temperature dependence and the F-value convention,
https://ebooks.inflibnet.ac.in/ftp1/chapter/thermal-death-time-curves/.
-/

open Set Chemistry.Kinetics.ThermalInactivation

namespace DomainsTest.Chemistry.ColdPointDominanceHeatingDose

example :
    fValue 60 10 (fun _ => 70) 2 ≤ fValue 60 10 (fun _ => 80) 2 ∧
      Real.logb 10 ((100 : ℝ) / (100 * Real.exp (-∫ s in (0 : ℝ)..2,
        rate 2 60 10 ((fun _ : ℝ => 70) s)))) ≤
      Real.logb 10 ((100 : ℝ) / (100 * Real.exp (-∫ s in (0 : ℝ)..2,
        rate 2 60 10 ((fun _ : ℝ => 80) s)))) := by
  exact (Domains.Chemistry.coldPointDominance_heatingDose 60 10 (by norm_num)).1
    (fun _ => 80) (fun _ => 70) 3 2 100 (by norm_num) (by norm_num)
    continuousOn_const continuousOn_const (fun _ _ => by norm_num) 2 (by norm_num)

example :
    fValue 60 10 (fun _ => 70) 2 = 20 ∧
      fValue 60 10 (fun _ => 80) 2 = 200 := by
  norm_num [fValue]

example :
    (100 - (100 - 20) * Real.exp (-2 * (-1 : ℝ))) ≤
      100 - (100 - 20) * Real.exp (-2 * (2 : ℝ)) := by
  exact ((Domains.Chemistry.coldPointDominance_heatingDose 60 10 (by norm_num)).2
    100 20 2 (by norm_num) (by norm_num)).1 (by norm_num : (-1 : ℝ) ≤ 2)

example :
    ((2 : ℝ) / 2) * (10 : ℝ) ^
      (((100 - (100 - 20) * Real.exp (-2 * ((2 : ℝ) / 2))) - 60) / 10) ≤
      fValue 60 10 (fun s => 100 - (100 - 20) * Real.exp (-2 * s)) 2 := by
  exact ((Domains.Chemistry.coldPointDominance_heatingDose 60 10 (by norm_num)).2
    100 20 2 (by norm_num) (by norm_num)).2 2 (by norm_num)

end DomainsTest.Chemistry.ColdPointDominanceHeatingDose
