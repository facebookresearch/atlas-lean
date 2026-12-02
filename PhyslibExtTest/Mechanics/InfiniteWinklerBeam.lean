/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.InfiniteWinklerBeam
import Mathlib.Tactic.NormNum

/-! Importer checks for the signed point-load solution and its interface derivatives. -/

open Mechanics.WinklerBeam Set

-- With `EI = 1` and `k = 4` the decay rate is one, so a negative load gives a negative
-- displacement at the origin. This instance exercises the public formula, not a second model.
example : deflection 1 4 (-8) 0 = -1 := by
  have hβ : decayRate 1 4 = 1 := by
    unfold decayRate
    rw [show (4 : ℝ) / (4 * 1) = 1 by norm_num, Real.one_rpow]
  norm_num [deflection, hβ, Real.cos_zero, Real.sin_zero]

example : ∃! w, IsPointLoadSolution 1 4 (-8) w :=
  existsUnique_pointLoadSolution (by norm_num) (by norm_num) (-8)

example (w : ℝ → ℝ) (h : IsPointLoadSolution 1 4 (-8) w) : w 0 = -1 := by
  rw [h.eq_deflection (by norm_num) (by norm_num)]
  have hβ : decayRate 1 4 = 1 := by
    unfold decayRate
    rw [show (4 : ℝ) / (4 * 1) = 1 by norm_num, Real.one_rpow]
  norm_num [deflection, hβ, Real.cos_zero, Real.sin_zero]

example : deriv (deflection 1 4 (-8)) 0 = 0 :=
  (hasDerivAt_deflection_zero _ _ _).deriv

example : iteratedDerivWithin 3 (deflection 1 4 (-8)) (Ici 0) 0 = -4 := by
  rw [show (-4 : ℝ) = (-8 : ℝ) / 2 by norm_num]
  simpa only [one_mul] using ei_mul_iteratedDerivWithin_three_deflection_zero
    (EI := 1) (k := 4) (by norm_num) (by norm_num) (-8)

example : (1 : ℝ) * (iteratedDerivWithin 3 (deflection 1 4 (-8)) (Ici 0) 0 -
    iteratedDerivWithin 3 (deflection 1 4 (-8)) (Iic 0) 0) = -8 :=
  ei_mul_thirdDerivative_jump (by norm_num) (by norm_num) (-8)

example (x : ℝ) : deflection 1 4 0 x = 0 := by
  simp [deflection]
