/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.SoftWTAPermittedSubspaces
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Single-winner gain and a perturbation of the all-active stationary state. -/

open Domains.Biology.Neuroscience.ThresholdLinear Domains.Biology.Neuroscience.SoftWTA Matrix

-- The single winner has gain four at the parameters of the three-unit example.
example (x y : ℝ) :
    (x = max 0 (5 + 5 / 4 * x - 2 * y) ∧ y = max 0 (1 / 4 * x)) ↔
      x = 20 ∧ y = 1 / 4 * x := by
  convert singleWinner_equilibrium_iff (α := 5 / 4) (β₁ := 2) (β₂ := 1 / 4)
    (I := 5) (x := x) (y := y) (by norm_num) (by norm_num) (by norm_num) using 2 <;> norm_num

-- Adding the mixed direction to the stationary rates produces a nonstationary solution tangent.
example : field (weights (5 / 4) 2 (1 / 4)) ![5, 4, 0] ![5, 7, 3] = ![1 / 4, -1 / 4, 0] := by
  funext i
  fin_cases i <;> norm_num [field, drive, weights, Fin.sum_univ_succ]
