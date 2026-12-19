/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeDirectionalResistanceInverse
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (c d : Fin n → ℝ) (pc : ∀ i, 0 < c i) (pd : ∀ i, 0 < d i)
    (same : ∀ i, (∑ S : Finset (Fin n) with i ∈ S, (∑ j ∈ S, c j)⁻¹) =
      ∑ S : Finset (Fin n) with i ∈ S, (∑ j ∈ S, d j)⁻¹) : c = d := by
  apply ((cube_directional_resistance_inverse n).2 c d pc pd).2.mp
  funext i; exact congrArg ((2/(2:ℝ)^n) * ·) (same i)
