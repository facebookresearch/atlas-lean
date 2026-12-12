/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.ParetoTail
import Mathlib.Tactic

/-!
# Tests for the tail of the Pareto distribution

* The Pareto distribution with scale `1` and shape `1` has tail `1/2` beyond `2`.
* The Pareto distribution with scale `2` and shape `2` has tail `1/4` beyond `4`, and total mass
  `1` beyond its scale.
* The Pareto densities are integrable.
-/

namespace MathlibExtTest.Probability.Distributions.ParetoTail

open MeasureTheory Set ProbabilityTheory

example : ∫ x in Ioi (2 : ℝ), paretoPDFReal 1 1 x = 1 / 2 := by
  rw [integral_Ioi_paretoPDFReal one_pos one_pos one_le_two]
  norm_num

example : ∫ x in Ioi (4 : ℝ), paretoPDFReal 2 2 x = 1 / 4 := by
  rw [integral_Ioi_paretoPDFReal two_pos two_pos (by norm_num), show (4 : ℝ) / 2 = 2 by norm_num,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  norm_num

example : ∫ x in Ioi (2 : ℝ), paretoPDFReal 2 2 x = 1 := by
  rw [integral_Ioi_paretoPDFReal two_pos two_pos le_rfl, div_self two_ne_zero, Real.one_rpow]

example : IntegrableOn (paretoPDFReal 2 2) (Ioi 3) :=
  (integrable_paretoPDFReal two_pos two_pos).integrableOn

example : Integrable (paretoPDFReal 1 3) := integrable_paretoPDFReal one_pos (by norm_num)

end MathlibExtTest.Probability.Distributions.ParetoTail
