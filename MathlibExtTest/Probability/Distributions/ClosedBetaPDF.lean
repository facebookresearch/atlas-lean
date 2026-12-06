/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ClosedBetaPDF
import Mathlib.Tactic.NormNum

/-! # Boundary and law checks for the closed-endpoint Beta density -/

namespace ProbabilityTheory.ClosedBetaPDFTests

open MeasureTheory
open scoped ENNReal

/-- A left shape below one gives an infinite density at zero. -/
public theorem singular_left_endpoint : closedBetaPDF (1 / 2) 1 0 = ∞ := by
  have hn : 0 < ENNReal.ofReal (1 / beta (1 / 2) 1) :=
    ENNReal.ofReal_pos.mpr (one_div_pos.mpr (beta_pos (by norm_num) (by norm_num)))
  rw [closedBetaPDF, ite_eq_left rfl, ENNReal.zero_rpow_of_neg (by norm_num : (1 : ℝ) / 2 - 1 < 0),
    ENNReal.mul_top hn.ne']

example : closedBetaPDF 1 (1 / 2) 1 = ∞ := by
  have hn : 0 < ENNReal.ofReal (1 / beta 1 (1 / 2)) :=
    ENNReal.ofReal_pos.mpr (one_div_pos.mpr (beta_pos (by norm_num) (by norm_num)))
  rw [closedBetaPDF, ite_eq_right (by norm_num), ite_eq_left rfl,
    ENNReal.zero_rpow_of_neg (by norm_num : (1 : ℝ) / 2 - 1 < 0), ENNReal.mul_top hn.ne']

example : closedBetaPDF 2 1 0 = 0 := by norm_num [closedBetaPDF]

example : closedBetaPDF 1 1 0 = 1 := by
  norm_num [closedBetaPDF, beta, Real.Gamma_nat_eq_factorial]

-- Changing a density on the endpoints changes its pointwise values, not its law.
example (a b : ℝ) : volume.withDensity (closedBetaPDF a b) = betaMeasure a b :=
  withDensity_congr_ae (closedBetaPDF_ae a b)

end ProbabilityTheory.ClosedBetaPDFTests
