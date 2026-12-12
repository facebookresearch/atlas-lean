/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.AbsoluteStability
import Mathlib.Tactic

/-!
# Tests for absolute stability and A-stability
-/

open MathlibExt.Analysis.Numerical

-- The implicit Euler region is larger than the left half-plane: `h̄ = 3` has `|1 − 3| = 2 > 1`.
example : (3 : ℂ) ∈ implicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_implicitEuler]
  show 1 < ‖(1 : ℂ) - 3‖
  norm_num

-- `h̄ = 1` is excluded by the degree condition, and `h̄ = 1/2` has the root `2` outside the disk.
example : (1 : ℂ) ∉ implicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_implicitEuler]
  show ¬ 1 < ‖(1 : ℂ) - 1‖
  norm_num
example : (1 / 2 : ℂ) ∉ implicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_implicitEuler]
  show ¬ 1 < ‖(1 : ℂ) - 1 / 2‖
  norm_num

-- The only root at `h̄ = −1` is `1/2`.
example (r : ℂ) : (implicitEuler.stabilityPoly (-1)).IsRoot r ↔ r = 1 / 2 := by
  rw [isRoot_implicitEuler_iff (by norm_num)]; norm_num

-- Explicit Euler is not A-stable: `h̄ = −3` has `Re h̄ < 0` but `|1 + h̄| = 2`.
example : ¬ explicitEuler.IsAStable := fun h => by
  have := h (show (-3 : ℂ) ∈ {hbar : ℂ | hbar.re < 0} by norm_num)
  rw [absoluteStabilityRegion_explicitEuler] at this
  change ‖(1 : ℂ) + -3‖ < 1 at this
  norm_num at this

-- Explicit Euler is absolutely stable at `h̄ = −1`.
example : (-1 : ℂ) ∈ explicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_explicitEuler]
  show ‖(1 : ℂ) + -1‖ < 1
  norm_num

-- Implicit Euler is A-stable, so in particular absolutely stable at `h̄ = −1 + 5i`.
example : (-1 + 5 * Complex.I) ∈ implicitEuler.absoluteStabilityRegion :=
  isAStable_implicitEuler (show (-1 + 5 * Complex.I).re < 0 by simp)
