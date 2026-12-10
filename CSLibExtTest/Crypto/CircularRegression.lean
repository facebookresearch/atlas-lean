/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.CircularRegression

/-! # Tests for the circular regression model

The angle of zero, the von Mises density at its location, the start of the iterates, and the
rounding of the output, including the upward tie. -/

@[expose] public section

namespace CSLibExtTest.Crypto.CircularRegression

open Cslib.Crypto.CircularRegression

/-- The angle of zero is zero. -/
example (p : ℕ) : angle p 0 = 0 := by
  simp [angle]

/-- At its location the von Mises density is `exp κ / (2π I₀(κ))`. -/
example (μ κ : ℝ) : vonMisesDensity μ κ μ = Real.exp κ / (2 * Real.pi * besselI0 κ) := by
  simp [vonMisesDensity]

/-- The iterates start at `initial`. -/
example {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (η initial : ℝ) : iterates p a b η initial 0 = initial :=
  rfl

/-- A half-integer iterate rounds upward. -/
example {m : ℕ} (p : ℕ) (a b : Fin m → ℤ) (η : ℝ) : output p a b η (1 / 2) 0 = 1 := by
  rw [output_eq_iff]
  norm_num [iterates]

end CSLibExtTest.Crypto.CircularRegression
