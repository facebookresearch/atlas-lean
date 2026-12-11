/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.StommelReducedDynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Stommel reduced-dynamics checks

Concrete consumers of `EarthScience.stommel_nondimensional_reduced_dynamics` in
`PhyslibExtTest.EarthScience.StommelReducedDynamics` use `V = 2`, `alpha = 2`, `d = 3`,
`k = beta = DeltaT0 = FS = 1` and observation time `t = 1`. Affine salinities satisfy
both salt budgets at that time. Contrasts `1`, `3` and `2` exercise thermally driven,
reversed and stagnant transport, with dimensionless derivatives `-1/2`, `-11/6`
and `-5/6`. Each instance checks the rescaled derivative and its transport regime.

## References

H. Stommel, *Thermohaline convection with two stable regimes of flow*,
Tellus 13(2) (1961), 224–230, https://doi.org/10.3402/tellusa.v13i2.9491;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3,
https://doi.org/10.1017/9781107588417.
-/

namespace PhyslibExtTest.EarthScience.StommelReducedDynamics

example : HasDerivAt (fun tau : ℝ =>
      ((36 - (3 / 2) * (tau / 3 - 1)) -
        (35 + (3 / 2) * (tau / 3 - 1))) / 2) (-(1 / 2)) 3 ∧
    0 < (1 : ℝ) / (1 * 2 * 1) := by
  have h1 : HasDerivAt (fun s : ℝ => 36 - (3 / 2) * (s - 1)) (-(3 / 2)) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (3 / 2)).const_sub 36
  have h2 : HasDerivAt (fun s : ℝ => 35 + (3 / 2) * (s - 1)) (3 / 2) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (3 / 2)).const_add 35
  have h := _root_.EarthScience.stommel_nondimensional_reduced_dynamics
    2 1 2 1 1 3 1 (1) 1
    (fun s : ℝ => 36 - (3 / 2) * (s - 1)) (fun s : ℝ => 35 + (3 / 2) * (s - 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (h1.congr_deriv (by norm_num)) (h2.congr_deriv (by norm_num))
  constructor
  · convert h.2.2.2.2.2.2.1 using 1 <;> norm_num
  · exact h.2.2.2.2.2.2.2.2.1.mp (by norm_num)

example : HasDerivAt (fun tau : ℝ =>
      ((38 - (11 / 2) * (tau / 3 - 1)) -
        (35 + (11 / 2) * (tau / 3 - 1))) / 2) (-(11 / 6)) 3 ∧
    (-1 : ℝ) / (1 * 2 * 1) < 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 38 - (11 / 2) * (s - 1)) (-(11 / 2)) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (11 / 2)).const_sub 38
  have h2 : HasDerivAt (fun s : ℝ => 35 + (11 / 2) * (s - 1)) (11 / 2) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (11 / 2)).const_add 35
  have h := _root_.EarthScience.stommel_nondimensional_reduced_dynamics
    2 1 2 1 1 3 1 (-1) 1
    (fun s : ℝ => 38 - (11 / 2) * (s - 1)) (fun s : ℝ => 35 + (11 / 2) * (s - 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (h1.congr_deriv (by norm_num)) (h2.congr_deriv (by norm_num))
  constructor
  · convert h.2.2.2.2.2.2.1 using 1 <;> norm_num
  · exact h.2.2.2.2.2.2.2.2.2.1.mp (by norm_num)

example : HasDerivAt (fun tau : ℝ =>
      ((37 - (5 / 2) * (tau / 3 - 1)) -
        (35 + (5 / 2) * (tau / 3 - 1))) / 2) (-(5 / 6)) 3 ∧
    (0 : ℝ) / (1 * 2 * 1) = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 37 - (5 / 2) * (s - 1)) (-(5 / 2)) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (5 / 2)).const_sub 37
  have h2 : HasDerivAt (fun s : ℝ => 35 + (5 / 2) * (s - 1)) (5 / 2) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (5 / 2)).const_add 35
  have h := _root_.EarthScience.stommel_nondimensional_reduced_dynamics
    2 1 2 1 1 3 1 (0) 1
    (fun s : ℝ => 37 - (5 / 2) * (s - 1)) (fun s : ℝ => 35 + (5 / 2) * (s - 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (h1.congr_deriv (by norm_num)) (h2.congr_deriv (by norm_num))
  constructor
  · convert h.2.2.2.2.2.2.1 using 1 <;> norm_num
  · exact h.2.2.2.2.2.2.2.2.2.2.mp (by norm_num)

end PhyslibExtTest.EarthScience.StommelReducedDynamics
