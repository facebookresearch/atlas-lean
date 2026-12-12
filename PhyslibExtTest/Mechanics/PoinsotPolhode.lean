/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PoinsotPolhode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Poinsot construction checks

Focused checks for `PhyslibExt.Mechanics.PoinsotPolhode`: the two energy forms agree at a
concrete inertia and angular velocity, the signed principal-axis points lie on the momentum
sphere, and the sign and axis selectors take their intended values.

These are elaboration and non-vacuity checks, not new results.
-/

namespace PhyslibExtTest.Mechanics.PoinsotPolhode

open Mechanics.Poinsot
open scoped Matrix

/-- With `J = (1, 2, 3)` and `ω = (1, 1, 1)`, both energy forms equal `3`. -/
example : momentumEnergy ![1, 2, 3] (momentum ![1, 2, 3] ![1, 1, 1]) =
    energy ![1, 2, 3] ![1, 1, 1] := by
  simp [momentumEnergy, energy, momentum, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

/-- The signed principal-axis points lie on the momentum sphere. -/
example (r : ℝ) (a s : Fin 2) : axisPoint r a s ∈ momentumSphere r := by
  change axisPoint r a s ⬝ᵥ axisPoint r a s = r ^ 2
  simp only [axisPoint, dotProduct_single, Pi.single_eq_same]
  fin_cases s <;> simp [sign] <;> ring

example : sign 0 = 1 ∧ sign 1 = -1 ∧ axis 0 = 0 ∧ axis 1 = 2 := by
  simp [sign, axis]

end PhyslibExtTest.Mechanics.PoinsotPolhode
