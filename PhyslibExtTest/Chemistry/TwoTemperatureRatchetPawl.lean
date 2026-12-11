/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.TwoTemperatureRatchetPawl

import Mathlib.Tactic.NormNum

/-!
# Tests for the two-temperature ratchet and pawl

These examples use `PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall`
with attempt frequency `2`, barrier energy `3`, step angle `2` and Boltzmann constant `1`.
They exercise rate balance, both bookkeeping directions, equal-temperature zero and
positive loads, stepping below and above the positive stall load, and the stall Carnot ratio.

## References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 46-1 to 46-4,
https://www.feynmanlectures.caltech.edu/I_46.html; J. M. R. Parrondo and P. Español,
“Criticism of Feynman's analysis of the ratchet as an engine”, *American Journal of Physics*
64 (1996), 1125–1130, https://doi.org/10.1119/1.18393.
-/

public section

namespace PhyslibExtTest.Chemistry.TwoTemperatureRatchetPawl

example : 2 * (Real.exp (-5 / 600) - Real.exp (-3 / 300)) =
    2 * Real.exp (-5 / 600) - 2 * Real.exp (-3 / 300) := by
  have h := PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall
    2 3 2 600 300 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.1 using 1 <;> norm_num

example :
    let step : Bool → ℝ × ℝ × ℝ := fun forward =>
      if forward then (3 + 1 * 2, 1 * 2, 3) else (-(3 + 1 * 2), -(1 * 2), -3)
    step true = (5, 2, 3) ∧ step false = (-5, -2, -3) := by
  have h := PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall
    2 3 2 600 300 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only
  constructor
  · convert h.2.1 using 1; norm_num
  · convert h.2.2.1 using 1; norm_num

example : 2 * (Real.exp (-3 / 300) - Real.exp (-3 / 300)) = 0 := by
  have h := PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall
    2 3 2 300 300 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.2.2.2.1 rfl rfl using 1; norm_num

example : 2 * (Real.exp (-5 / 300) - Real.exp (-3 / 300)) < 0 := by
  have h := PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall
    2 3 2 300 300 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.2.2.2.2.1 rfl (by norm_num) using 1; norm_num

example : 0 < 2 * (Real.exp (-4 / 600) - Real.exp (-3 / 300)) := by
  have h := PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall
    2 3 2 600 300 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.2.2.2.2.2.1.mpr (by norm_num) using 1; norm_num

example : ¬ (0 < 2 * (Real.exp (-7 / 600) - Real.exp (-3 / 300))) := by
  have h := PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall
    2 3 2 600 300 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro hpositive
  have hrate : 0 < 2 * (Real.exp (-(3 + 2 * 2) / (1 * 600)) -
      Real.exp (-3 / (1 * 300))) := by
    convert hpositive using 1; norm_num
  have hthreshold := h.2.2.2.2.2.1.mp hrate
  norm_num at hthreshold

example :
    let Lstar : ℝ := 3 * (600 - 300) / (300 * 2)
    0 < Lstar ∧ Lstar * 2 = 3 ∧
      2 * (Real.exp (-(3 + Lstar * 2) / 600) - Real.exp (-3 / 300)) = 0 ∧
      Lstar * 2 / (3 + Lstar * 2) = 1 / 2 ∧
      Lstar * 2 / (3 + Lstar * 2) =
        _root_.Chemistry.Thermodynamics.carnotEfficiency 300 600 := by
  have h := PhyslibExt.Physics.twoTemperatureRatchetPawl_balance_stall
    2 3 2 600 300 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstall := h.2.2.2.2.2.2 (by norm_num)
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · convert hstall.1 using 1; norm_num
  · convert hstall.2.1 using 1; norm_num
  · convert hstall.2.2.1 using 1; norm_num
  · exact hstall.2.2.2

end PhyslibExtTest.Chemistry.TwoTemperatureRatchetPawl
