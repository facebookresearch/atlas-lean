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

private theorem linear_mean (y : ℝ) : horizontalMean 2 Prod.fst y = 1 := by
  change (⨍ x in (0 : ℝ)..2, x) = 1
  rw [interval_average_eq_div, integral_id]
  norm_num

-- A nonconstant slice has nonzero fluctuation: on a cell of width two the mean of x is one.
example (y : ℝ) : fluctuation 2 Prod.fst (0, y) = -1 := by
  simp [fluctuation, linear_mean]

-- The fluctuation and mean contributions are respectively 2/3 and 2.
example (y : ℝ) : (∫ x in (0 : ℝ)..2, fluctuation 2 Prod.fst (x, y) ^ 2) = 2 / 3 := by
  have h := slice_energy_split (L := 2) (y := y) (f := Prod.fst) (by norm_num) continuous_id
  norm_num [linear_mean, integral_pow] at h
  linarith

-- The effective drift points downwards for a negative gradient and vanishes at a critical point.
example : chemotacticVelocity (fun s => s / (1 + s)) 2 (0, -1) = (0, -(2 / 3)) := by
  rw [velocity_vertical]
  norm_num [verticalVelocity]

example (φ : ℝ → ℝ) (χ : ℝ) : verticalVelocity φ χ 0 = 0 := by simp [verticalVelocity]

-- On a 3-4-5 gradient, the unit-speed limiter multiplies both components by 1/5.
example : chemotacticVelocity (fun _ => 1) 1 (3, 4) = (3 / 5, 4 / 5) := by
  have h : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [chemotacticVelocity, h]

-- A constant nonzero driving path has zero increments; it cannot shift the initial point.
example : ¬DrivenSearch (MeasureTheory.Measure.dirac ()) 1 (0 : ℝ) (fun _ _ => 1)
    (fun _ => 0) (fun _ _ => 1) := by
  intro h
  simpa using h.initial

-- The strip includes both edges and their translates; the disk uses Euclidean, not max, distance.
example : (16 : ℝ) ∈ targetStrip 10 1 := by
  exact ⟨1, by norm_num⟩

example : ((15, -5) : ℝ × ℝ) ∈ targetDisk 10 1 := by
  exact ⟨1, -1, by norm_num⟩

-- Both coordinate offsets are only 3/4 at the nearest center, but their squared lengths sum to 9/8.
example : ((23 / 4, 23 / 4) : ℝ × ℝ) ∉ targetDisk 10 1 := by
  rintro ⟨k, j, hj⟩
  have lower (i : ℤ) : (3 / 4 : ℝ) ^ 2 ≤ (23 / 4 - (10 / 2 + (i : ℝ) * 10)) ^ 2 := by
    by_cases hi : i ≤ 0
    · have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast hi
      nlinarith [sq_nonneg (23 / 4 - (10 / 2 + (i : ℝ) * 10) - 3 / 4)]
    · have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      nlinarith [sq_nonneg (23 / 4 - (10 / 2 + (i : ℝ) * 10) + 3 / 4)]
  have hh := Real.lt_sq_of_sqrt_lt hj
  dsimp at hh
  nlinarith [lower k, lower j]

-- A nonconstant vertical mode fixes the sign in the original two-dimensional equation.
example (A : ℝ) (u : ℝ → ℝ) :
    ChemicalEquation A u (fun z => 2 * Real.cos z.2) (fun z => Real.cos z.2) := by
  apply (vertical_chemical_equation_iff A u (fun y => 2 * Real.cos y) Real.contDiff_cos).2
  intro y
  have h : deriv (fun x => -Real.sin x) y = -Real.cos y := (Real.hasDerivAt_sin y).neg.deriv
  rw [Real.deriv_cos', h]
  ring

end ShearFlowSearch
