/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Transport.SerialTransitGamma

/-!
# Tests for the gamma residence-time distribution of tanks in series

These tests specialize the collected statement: two tanks (`k = 1`) with total residence time
`2`, a single tank, the tolerance bound at a concrete tolerance, and a unit change by `60`.
-/

open MeasureTheory ProbabilityTheory Chemistry.Transport

namespace DomainsTest.Chemistry.Transport.SerialTransitGamma

-- Two tanks with `τ = 2`: shape `2`, rate `1`, mean `2`, variance `2`.
example : serialTransitLaw 1 2 = gammaMeasure 2 1 := by
  have h := (tanksInSeries_residenceTime_isGamma 1 (τ := 2) (by norm_num)).2.2.1
  norm_num at h
  exact h

example : variance id (serialTransitLaw 1 2) = 2 := by
  have h := (tanksInSeries_residenceTime_isGamma 1 (τ := 2) (by norm_num)).2.2.2.2.2.2.1
  norm_num at h
  exact h

-- A single tank is the exponential law with rate `1 / τ`.
example : serialTransitLaw 0 3 = expMeasure 3⁻¹ :=
  (tanksInSeries_residenceTime_isGamma 0 (τ := 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.1 rfl

-- The tolerance bound for two tanks, `τ = 2` and `ε = 1`: `min 1 (4 / 2) = 1`.
example : (serialTransitLaw 1 2).real {t | 1 ≤ |t - 2|} ≤ 1 := by
  have h := (tanksInSeries_residenceTime_isGamma 1 (τ := 2) (by norm_num)).2.2.2.2.2.2.2.1 1
    (by norm_num)
  norm_num at h
  exact h

-- Measuring in minutes instead of hours (`c = 60`) multiplies the mean by `60`.
example : (∫ t : ℝ, t ∂(serialTransitLaw 4 1).map (fun t ↦ 60 * t)) = 60 := by
  have h := ((tanksInSeries_residenceTime_isGamma 4 (τ := 1) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2.1
    60 (by norm_num)).2.1
  norm_num at h
  exact h

end DomainsTest.Chemistry.Transport.SerialTransitGamma
