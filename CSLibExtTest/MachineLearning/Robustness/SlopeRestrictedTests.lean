/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Robustness.SlopeRestricted
import Mathlib.Tactic.NormNum

/-!
# Tests for slope-restricted activation functions

* **Boundary slopes.** The identity is slope-restricted on `[1, 1]`, so `α = β` is allowed.
  Doubling is not slope-restricted on `[0, 1]`. Negative lower bounds and reversed intervals are
  excluded by the definition's domain proofs.
* **The sector form at the diagonal and off it.** The equivalence gives the ReLU sector inequality at
  `x = 2`, `y = -1`, and the matrix form for the sigmoid at `x = y`. A constant function satisfies
  the sector form and so is slope-restricted on `[0, 1]`.
* **The hypothesis `α ≤ β` is needed.** For `α = 1`, `β = 0` the identity satisfies the sector form
  at every pair of points, but `[1, 0]` is outside the domain of `SlopeRestricted`.
* **tanh.** Its difference quotient between `0` and `1` lies in `[0, 1]`.
-/

namespace Cslib.MachineLearning.SlopeRestrictedTests

open Cslib.MachineLearning.Robustness Matrix

/-- The identity is slope-restricted on `[1, 1]`. -/
example : SlopeRestricted 1 1 zero_le_one le_rfl id := by
  intro x y hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  simp [div_self hd]

/-- Doubling has every difference quotient equal to `2`, outside `[0, 1]`. -/
example : ¬ SlopeRestricted 0 1 le_rfl zero_le_one (fun x => 2 * x) := by
  intro h
  have := (h 1 0 one_ne_zero).2
  norm_num at this

/-- A negative lower bound is outside the definition's domain. -/
example : ¬ (0 ≤ (-1 : ℝ)) := by norm_num

/-- The sector inequality for ReLU at `x = 2`, `y = -1`. -/
example :
    0 ≤ (DepthSeparation.relu 2 - DepthSeparation.relu (-1) - 0 * (2 - (-1))) *
      (1 * (2 - (-1)) - (DepthSeparation.relu 2 - DepthSeparation.relu (-1))) :=
  (slopeRestricted_iff_sector le_rfl zero_le_one).1 slopeRestricted_relu 2 (-1)

/-- The matrix form for the sigmoid on the diagonal `x = y`. -/
example (x : ℝ) :
    0 ≤ ![x - x, Real.sigmoid x - Real.sigmoid x] ⬝ᵥ
      (!![-2 * 0 * 1, 0 + 1; 0 + 1, -2] *ᵥ ![x - x, Real.sigmoid x - Real.sigmoid x]) :=
  (slopeRestricted_iff_quadraticForm le_rfl zero_le_one).1 slopeRestricted_sigmoid x x

/-- A constant function satisfies the sector form, so it is slope-restricted on `[0, 1]`. -/
example : SlopeRestricted 0 1 le_rfl zero_le_one (fun _ => (3 : ℝ)) := by
  rw [slopeRestricted_iff_sector le_rfl zero_le_one]
  intro x y
  simp

/-- For the reversed bounds `α = 1`, `β = 0`, the identity satisfies the sector form at every
pair of points, but there is no proof of the required endpoint order. -/
example :
    (∀ x y : ℝ, 0 ≤ (id x - id y - 1 * (x - y)) * (0 * (x - y) - (id x - id y))) ∧
      ¬ ((1 : ℝ) ≤ 0) :=
  ⟨fun x y => by simp, by norm_num⟩

/-- The difference quotient of `tanh` between `0` and `1` lies in `[0, 1]`. -/
example :
    0 ≤ (Real.tanh 1 - Real.tanh 0) / (1 - 0) ∧ (Real.tanh 1 - Real.tanh 0) / (1 - 0) ≤ 1 :=
  slopeRestricted_tanh 1 0 one_ne_zero

end Cslib.MachineLearning.SlopeRestrictedTests
