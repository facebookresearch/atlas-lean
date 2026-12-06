/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for correlation polynomials, pattern avoidance and Conway's odds
-/
module

import Domains.Biology.ComputationalBiology.StringCorrelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.ComputationalBiology.StringCorrelation

open Domains.Biology.ComputationalBiology.StringCorrelation
open MeasureTheory

private noncomputable def fairCoin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac false + (2 : ENNReal)⁻¹ • Measure.dirac true

private instance : IsProbabilityMeasure fairCoin where
  measure_univ := by
    simp only [fairCoin, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma fairCoin_uniform : IsUniformLetterLaw fairCoin := by
  intro a
  cases a <;>
    simp [fairCoin, Fintype.card_bool, Measure.dirac_apply' _ MeasurableSet.of_discrete]

/-- Concrete check of `avoidSeries_mul_eq` on the binary pattern `TF`. -/
example :
    PowerSeries.mk (fun n => (avoidCount [true, false] n : ℤ)) *
        (PowerSeries.X ^ ([true, false].length) +
          (1 - (Fintype.card Bool : PowerSeries ℤ) * PowerSeries.X) *
            corrSeries [true, false]) = corrSeries [true, false] :=
  avoidSeries_mul_eq [true, false] (by decide) (by decide)

/-- Concrete check of `lintegral_waitingTime`: expected waiting time for `TT` is `2 + 4 = 6`. -/
example :
    ∫⁻ ω, ((waitingTime [true, true] ω : ℕ∞) : ENNReal) ∂textLaw fairCoin = 6 := by
  rw [lintegral_waitingTime fairCoin fairCoin_uniform (by decide) [true, true] (by decide)]
  have hset : corrSet [true, true] [true, true] = {1, 2} := by decide
  rw [hset, Fintype.card_bool]
  norm_num

/-- Concrete check of `lintegral_waitingTime`: expected waiting time for `TF` is `4`. -/
example :
    ∫⁻ ω, ((waitingTime [true, false] ω : ℕ∞) : ENNReal) ∂textLaw fairCoin = 4 := by
  rw [lintegral_waitingTime fairCoin fairCoin_uniform (by decide) [true, false] (by decide)]
  have hset : corrSet [true, false] [true, false] = {2} := by decide
  rw [hset, Fintype.card_bool]
  norm_num

/-- Concrete check of `conway_odds` on Penney's game (`HHT` vs `THH`): `THH` wins with 3:1 odds. -/
example :
    (textLaw fairCoin
        {ω | waitingTime [false, true, true] ω < waitingTime [true, true, false] ω}).toReal =
      3 * (textLaw fairCoin
        {ω | waitingTime [true, true, false] ω < waitingTime [false, true, true] ω}).toReal := by
  have h := conway_odds fairCoin fairCoin_uniform
    [true, true, false] [false, true, true]
    (by decide) (by decide) (by decide) (by decide)
  have hBB_set : corrSet [false, true, true] [false, true, true] = {3} := by decide
  have hBA_set : corrSet [false, true, true] [true, true, false] = {1, 2} := by decide
  have hAA_set : corrSet [true, true, false] [true, true, false] = {3} := by decide
  have hAB_set : corrSet [true, true, false] [false, true, true] = {1} := by decide
  have hBB : corr [false, true, true] [false, true, true] 2 = 4 := by
    rw [corr, hBB_set]; norm_num
  have hBA : corr [false, true, true] [true, true, false] 2 = 3 := by
    rw [corr, hBA_set]; norm_num
  have hAA : corr [true, true, false] [true, true, false] 2 = 4 := by
    rw [corr, hAA_set]; norm_num
  have hAB : corr [true, true, false] [false, true, true] 2 = 1 := by
    rw [corr, hAB_set]; norm_num
  rw [hBB, hBA, hAA, hAB] at h
  norm_num at h
  linarith

end DomainsTest.Biology.ComputationalBiology.StringCorrelation
