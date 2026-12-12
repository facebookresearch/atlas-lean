/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk

/-!
# Tests for the spatio-temporal Poisson relative-risk model

Witnesses: on two areas and two age groups with national incidences `(1, 2)` and populations
`(3, 4)` and `(5, 6)` the expected counts are `11` and `17`; on the complete graph on three areas
the conditional mean of the Besag effect at area `0` for `s = (1, 2, 6)` is `4`; the
second-order random-walk prior does not see an affine trend.
-/

open Domains.Biology.Epidemiology.SpatioTemporalPoissonRelativeRisk

namespace SpatioTemporalPoissonRelativeRiskTest

example : expectedCount ![(1 : ℝ), 2] ![![3, 4], ![5, 6]] 0 = 11 := by
  simp [expectedCount, Fin.sum_univ_two]
  norm_num

example : expectedCount ![(1 : ℝ), 2] ![![3, 4], ![5, 6]] 1 = 17 := by
  simp [expectedCount, Fin.sum_univ_two]
  norm_num

example : icarConditionalMean (fun a b : Fin 3 => a ≠ b) ![(1 : ℝ), 2, 6] 0 = 4 := by
  have h : (Finset.univ.filter (fun b : Fin 3 => (0 : Fin 3) ≠ b)) = {1, 2} := by decide
  simp [icarConditionalMean, h]
  norm_num

example : rw2LogDensity 5 1 (fun t => 2 * (t : ℝ) + 1) = 0 := by
  simp [rw2LogDensity, secondDifference, Finset.sum_range_succ]
  ring

example (c : ℝ) : (CubicPolynomial.mk c 0 0 0).eval 7 = c := by
  simp [CubicPolynomial.eval]

end SpatioTemporalPoissonRelativeRiskTest
