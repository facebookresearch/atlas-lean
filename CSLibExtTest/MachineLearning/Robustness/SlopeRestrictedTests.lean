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

* **Boundary slopes.** The identity is slope-restricted on `[1, 1]`, so the page's `α = β` case is
  inhabited; doubling is not slope-restricted on `[0, 1]`; no function is slope-restricted when
  `α > β`.
* **The sector form at the diagonal and off it.** The equivalence gives the ReLU sector inequality at
  `x = 2`, `y = -1`, and the matrix form for the sigmoid at `x = y`. A constant function satisfies
  the sector form and so is slope-restricted on `[0, 1]`.
* **The hypothesis `α ≤ β` is needed.** For `α = 1`, `β = 0` the identity satisfies the sector form
  at every pair of points but is not slope-restricted.
* **tanh.** Its difference quotient between `0` and `1` lies in `[0, 1]`.
-/

namespace Cslib.MachineLearning.SlopeRestrictedTests

open Cslib.MachineLearning.Robustness Matrix

/-- The identity is slope-restricted on `[1, 1]`. -/
example : SlopeRestricted 1 1 id := by
  intro x y hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  simp [div_self hd]

/-- Doubling has every difference quotient equal to `2`, outside `[0, 1]`. -/
example : ¬ SlopeRestricted 0 1 (fun x => 2 * x) := by
  intro h
  have := (h 1 0 one_ne_zero).2
  norm_num at this

/-- No function is slope-restricted on `[1, 0]`. -/
example (φ : ℝ → ℝ) : ¬ SlopeRestricted 1 0 φ := by
  intro h
  obtain ⟨h₁, h₂⟩ := h 1 0 one_ne_zero
  linarith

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
example : SlopeRestricted 0 1 (fun _ => (3 : ℝ)) := by
  rw [slopeRestricted_iff_sector le_rfl zero_le_one]
  intro x y
  simp

/-- Without `α ≤ β` the equivalence fails: for `α = 1`, `β = 0` the identity satisfies the sector
form at every pair of points, but no function is slope-restricted on `[1, 0]`. -/
example :
    (∀ x y : ℝ, 0 ≤ (id x - id y - 1 * (x - y)) * (0 * (x - y) - (id x - id y))) ∧
      ¬ SlopeRestricted 1 0 id := by
  refine ⟨fun x y => by simp, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := h 1 0 one_ne_zero
  linarith

/-- The difference quotient of `tanh` between `0` and `1` lies in `[0, 1]`. -/
example :
    0 ≤ (Real.tanh 1 - Real.tanh 0) / (1 - 0) ∧ (Real.tanh 1 - Real.tanh 0) / (1 - 0) ≤ 1 :=
  slopeRestricted_tanh 1 0 one_ne_zero

end Cslib.MachineLearning.SlopeRestrictedTests
