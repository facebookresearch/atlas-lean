/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.ShearFlowChemotacticSearch
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-! # Checks on the horizontal projection, the effective velocity, and the periodic targets -/

@[expose] public section

namespace ShearFlowSearch

-- A nonconstant slice has nonzero fluctuation: on a cell of width two the mean of x is one.
example (y : ℝ) : fluctuation 2 Prod.fst (0, y) = -1 := by
  norm_num [fluctuation, horizontalMean, interval_average_eq_div, integral_id]

-- The fluctuation and mean contributions are respectively 2/3 and 2.
example (y : ℝ) : (∫ x in (0 : ℝ)..2, fluctuation 2 Prod.fst (x, y) ^ 2) = 2 / 3 := by
  have h := slice_energy_split (L := 2) (y := y) (f := Prod.fst) (by norm_num) continuous_id
  norm_num [horizontalMean, interval_average_eq_div, integral_id, integral_pow] at h
  linarith

-- The effective drift points downwards for a negative gradient and vanishes at a critical point.
example : chemotacticVelocity (fun s => s / (1 + s)) 2 (0, -1) = (0, -(2 / 3)) := by
  rw [velocity_vertical]
  norm_num [verticalVelocity]

example (φ : ℝ → ℝ) (χ : ℝ) : verticalVelocity φ χ 0 = 0 := by simp [verticalVelocity]

-- The strip includes both edges and their translates; the disk uses Euclidean, not max, distance.
example : (16 : ℝ) ∈ targetStrip 10 1 := by
  exact ⟨1, by norm_num⟩

example : ((15, -5) : ℝ × ℝ) ∈ targetDisk 10 1 := by
  exact ⟨1, -1, by norm_num⟩

-- A nonconstant vertical mode fixes the sign of the averaged elliptic operator.
example (y : ℝ) : -deriv (deriv Real.cos) y + Real.cos y = 2 * Real.cos y := by
  have h : deriv (fun x => -Real.sin x) y = -Real.cos y := (Real.hasDerivAt_sin y).neg.deriv
  rw [Real.deriv_cos', h]
  ring

end ShearFlowSearch
