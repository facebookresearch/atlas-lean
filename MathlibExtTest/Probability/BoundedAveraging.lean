/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BoundedAveraging
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory.BoundedAveraging Finset

-- Any split over the two points gives equality even when the event includes its boundary.
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let X : Bool → ℝ := fun b => if b then 1 else 1/4
    μ.real {b | X b ≤ 1/4} = (1 - ∫ b, X b ∂μ) / (1 - 1/4) := by
  intro X
  apply mass_eq_of_two_values (measurable_of_countable _) (by norm_num) (by norm_num)
  exact Filter.Eventually.of_forall fun b => by cases b <;> simp [X]

-- The absolute threshold may be zero and the random variable identically one.
example (μ : Measure Bool) [IsProbabilityMeasure μ] : μ.real {_x : Bool | (1 : ℝ) ≤ 0} = 0 := by
  have hh := mass_eq_of_two_values (μ := μ) (X := fun _ => (1 : ℝ)) measurable_const
    (t := 0) (by norm_num) (by norm_num) (Filter.Eventually.of_forall fun _ => Or.inr rfl)
  rw [integral_const, probReal_univ] at hh
  simpa using hh

-- An observation of zero mean puts every position at or above the half-mean threshold.
example : (univ.filter (fun _ : Fin 3 => (0:ℝ)/2 ≤ 0)).card = 3 := by norm_num
