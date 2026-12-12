/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.StochasticPredatorPreyDisease

/-! Tests for the stochastic predator–prey model with disease in the predator: a parameter set
satisfying the standing assumptions, the value of the standard incidence, its bounds on each
predator class, and the range of the predator carrying capacity. -/

open Set

namespace DomainsTest.Biology.Ecology.StochasticPredatorPreyDisease

open Domains.Biology.Ecology.StochasticPredatorPreyDisease

/-- A parameter set with unit scales: prey growth `2`, predation `1`, incidence `β* = 1` with
`k = 1`, recovery `1/2` and removal `1`, so `γ < α`. -/
noncomputable def testParams : Parameters where
  a₁ := 2
  b₁ := 1
  a := 1
  b := 1
  c := 1
  h := 1
  a₂ := 1
  βstar := 1
  k := 1
  γ := 1 / 2
  α := 1
  σ₁ := 1
  σ₂ := 1
  σ₃ := 1

/-- The test parameters satisfy the standing assumptions, including `γ < α`. -/
theorem hypotheses_testParams : Hypotheses testParams := by
  refine ⟨by norm_num [testParams], by norm_num [testParams], by norm_num [testParams],
    by norm_num [testParams], by norm_num [testParams], by norm_num [testParams],
    by norm_num [testParams], by norm_num [testParams], by norm_num [testParams],
    by norm_num [testParams], by norm_num [testParams], ?_⟩
  refine ⟨by norm_num [testParams], by norm_num [testParams], by norm_num [testParams]⟩

/-- At `S = I = 1` the standard incidence is `1/3`. -/
theorem incidence_value : testParams.incidence 1 1 = 1 / 3 := by
  norm_num [Parameters.incidence, testParams]

/-- The incidence times either class is at most `β*`, here `1/3 ≤ 1`. -/
theorem incidence_mul_le_value :
    testParams.incidence 1 1 * 1 ≤ testParams.βstar ∧
      testParams.incidence 1 1 * 1 ≤ testParams.βstar :=
  hypotheses_testParams.incidence_mul_le_betaStar (by norm_num) (by norm_num)

/-- At prey density `1` the predator carrying capacity is `1 / (1/2 + 1) = 2/3`. -/
theorem predatorCapacity_value : testParams.predatorCapacity 1 = 2 / 3 := by
  norm_num [Parameters.predatorCapacity, testParams]

/-- That value lies in the range `[a₂c/(1 + hc), a₂/h] = [1/2, 1]`. -/
theorem predatorCapacity_mem_value :
    testParams.predatorCapacity 1 ∈ Icc (1 / 2 : ℝ) 1 := by
  have h := hypotheses_testParams.predatorCapacity_mem_Icc (x := 1) (by norm_num)
  constructor
  · have := h.1
    norm_num [testParams] at this ⊢
    linarith [this]
  · have := h.2
    norm_num [testParams] at this ⊢
    linarith [this]

/-- Infected predators are removed faster than they recover. -/
theorem gamma_lt_alpha_value : testParams.γ < testParams.α :=
  hypotheses_testParams.gamma_lt_alpha

end DomainsTest.Biology.Ecology.StochasticPredatorPreyDisease
