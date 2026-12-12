/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Quantum.BellOppositeRotations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests of the two real Bell rotations -/

namespace MathlibExtTest.BellOppositeRotations

open _root_.BellOppositeRotations Real

-- Turning both analyzers by the same amount cannot create a disagreement on this Bell state.
example (t : ℝ) : outcomeMass t t 0 0 = 1 / 2 ∧ outcomeMass t t 0 1 = 0 := by
  simp [outcomeMass_eq]

-- At the two nonzero angles every pair of outcomes has mass 1/4.
example (a b : Fin 2) : outcomeMass (π / 8) (-(π / 8)) a b = 1 / 4 := by
  rw [outcomeMass_eq, show π / 8 - -(π / 8) = π / 4 by ring, cos_pi_div_four, sin_pi_div_four]
  simp only [ite_self]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

-- The four masses add to one; even after arbitrary local rotations neither output is biased.
example (s t : ℝ) (a : Fin 2) : (∑ b : Fin 2, outcomeMass s t a b) = 1 / 2 ∧
    (∑ b : Fin 2, outcomeMass s t b a) = 1 / 2 := by
  fin_cases a <;> simp [Fin.sum_univ_two, outcomeMass_eq] <;> nlinarith [sin_sq_add_cos_sq (s - t)]

example (s t : ℝ) : (∑ a : Fin 2, ∑ b : Fin 2, outcomeMass s t a b) = 1 := by
  simp [Fin.sum_univ_two, outcomeMass_eq]
  nlinarith [sin_sq_add_cos_sq (s - t)]

-- Without rotations the outputs agree on every question, so only (1,1) loses.
example : winProbability 0 = 3 / 4 := by
  norm_num [winProbability, Fin.sum_univ_two, outcomeMass_eq]

-- The book's strategy is strictly suboptimal even within the one-parameter family.
example : winProbability (π / 8) < winProbability (π / 6) := by
  rw [winProbability_pi_div_eight.1, (winProbability_optimal_opposite 0).2]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end MathlibExtTest.BellOppositeRotations
