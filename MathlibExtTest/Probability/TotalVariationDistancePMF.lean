/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TotalVariationDistancePMF
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the total variation norm of discrete laws

* Two distinct point masses are at total variation norm `2`.
* The law on `Bool` with masses `1 / 2` is at total variation norm `1` from a point mass.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Probability.TotalVariationDistance

namespace MathlibExtTest.Probability.TotalVariationDistancePMF

/-- Two distinct point masses are at total variation norm `2`. -/
example : tvDist (PMF.pure true).toMeasure (PMF.pure false).toMeasure = 2 := by
  rw [(tvDist_toMeasure_eq_tsum_abs_sub _ _).2, tsum_fintype, Fintype.sum_bool]
  simp [PMF.pure_apply]
  norm_num

/-- The law on `Bool` with masses `1 / 2` is at total variation norm `1` from a point mass. -/
example : tvDist (PMF.ofFintype (fun _ : Bool => 2⁻¹)
      (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])).toMeasure
    (PMF.pure true).toMeasure = 1 := by
  rw [(tvDist_toMeasure_eq_tsum_abs_sub _ _).2, tsum_fintype, Fintype.sum_bool]
  simp [PMF.pure_apply]
  norm_num

end MathlibExtTest.Probability.TotalVariationDistancePMF
