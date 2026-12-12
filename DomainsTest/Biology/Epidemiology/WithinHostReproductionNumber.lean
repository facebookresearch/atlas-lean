/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WithinHostReproductionNumber
import Mathlib.Tactic.NormNum

/-!
# Tests for the within-host reproduction number

These tests check the equilibrium and derivative, supercritical and subcritical growth,
the threshold, partial and complete antiviral blockade, and an infection-free target pool.
-/

namespace DomainsTest.Biology.Epidemiology.WithinHostReproductionNumber

open WantedExt.Biology.WithinHostReproductionNumberWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

example : field 1 2 1 4 1 ![1, 0, 0, 0] = 0 ∧
    HasFDerivAt (field 1 2 1 4 1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian 1 2 1 4 1 1)))
      ![1, 0, 0, 0] := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 4 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

example : R0 (newInfections 1 1) (transfers 1 2 1 4 1 1) = 2 := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 4 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.2.2.1 using 1; norm_num

example : ∃ r : ℝ, 0 < r ∧
    (r : ℂ) ∈ spectrum ℂ ((jacobian 1 2 1 4 1 1).map (algebraMap ℝ ℂ)) := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 4 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply h.2.2.2.1.2
  rw [h.2.2.1]
  norm_num

example : R0 (newInfections 1 1) (transfers 1 2 1 1 1 1) = 1 / 2 ∧
    ¬∃ r : ℝ, 0 < r ∧
      (r : ℂ) ∈ spectrum ℂ ((jacobian 1 2 1 1 1 1).map (algebraMap ℝ ℂ)) := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · convert h.2.2.1 using 1; norm_num
  · rw [h.2.2.2.1, h.2.2.1]
    norm_num

example : R0 (newInfections 1 1) (transfers 1 2 1 2 1 1) = 1 ∧
    ¬∃ r : ℝ, 0 < r ∧
      (r : ℂ) ∈ spectrum ℂ ((jacobian 1 2 1 2 1 1).map (algebraMap ℝ ℂ)) := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · convert h.2.2.1 using 1; norm_num
  · rw [h.2.2.2.1, h.2.2.1]
    norm_num

example : R0 (newInfections 1 1) (transfers 1 2 1 ((1 - 1 / 4) * 4) 1 1) = 3 / 2 := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 4 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h.2.2.2.2 (1 / 4) (by norm_num [Set.mem_Icc]), h.2.2.1]
  norm_num

example : R0 (newInfections 1 1) (transfers 1 2 1 0 1 1) = 0 := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 4 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h.2.2.2.2 1 (by norm_num [Set.mem_Icc])

example : R0 (newInfections 1 0) (transfers 1 2 1 4 1 0) = 0 := by
  have h := reproductionNumber_eq_and_growth_iff 1 2 1 4 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h.2.2.1

end DomainsTest.Biology.Epidemiology.WithinHostReproductionNumber
