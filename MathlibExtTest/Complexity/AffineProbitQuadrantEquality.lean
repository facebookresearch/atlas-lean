/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineProbitQuadrantEquality
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Unit slope: the expected cdf equals the cdf at thresholds divided by `√2`. -/
example (L : Fin 2 → E2 →L[ℝ] ℝ) (b : Fin 2 → ℝ) :
    (∫ z, (stdGaussian E2).real {w | ∀ j, L j w ≤ 1 * L j z + b j} ∂stdGaussian E2) =
      (stdGaussian E2).real {w | ∀ j, L j w ≤ b j / √(1 + 1 ^ 2)} :=
  affine_probit_quadrant_equality L 1 b

/-- A negative slope rescales the thresholds by `√(1 + (-2) ^ 2)`. -/
example (L : Fin 2 → E2 →L[ℝ] ℝ) (b : Fin 2 → ℝ) :
    (∫ z, (stdGaussian E2).real {w | ∀ j, L j w ≤ -2 * L j z + b j} ∂stdGaussian E2) =
      (stdGaussian E2).real {w | ∀ j, L j w ≤ b j / √(1 + (-2) ^ 2)} :=
  affine_probit_quadrant_equality L (-2) b

/-- Singular boundary case: a zero observation at threshold zero; since the cdf uses `≤`, the
event is certain and both sides equal `1`. -/
example (a : ℝ) :
    (∫ z, (stdGaussian E2).real {w | ∀ _ : Fin 1, (0 : E2 →L[ℝ] ℝ) w ≤
      a * (0 : E2 →L[ℝ] ℝ) z + 0} ∂stdGaussian E2) = 1 := by
  rw [affine_probit_quadrant_equality (fun _ : Fin 1 => (0 : E2 →L[ℝ] ℝ)) a (fun _ => 0)]
  simp
