/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DengueZikaCoinfection

/-! Tests for the dengue–Zika coinfection model: numerical values of the dengue and Zika
numbers, an instance of the Zika characteristic quadratic, a witness that the Zika-only
equilibrium conditions are satisfiable, and the invasion factors on that witness. -/

open Real

namespace DomainsTest.Biology.Epidemiology.DengueZikaCoinfection

open Domains.Biology.Epidemiology.DengueZikaCoinfection

/-- A model with one human and one mosquito per capita unit, unit death rates, dengue rates
`β_vd = 2`, `β_hd = 3` and `γ_d = 1`, Zika rates `β_vz = 1`, `β_hz = 5`, `γ_z = 1` and no
sexual transmission, and no coinfection modification (`ν = k = 1`). -/
def testModel : Model where
  Nh := 1
  Nv := 1
  μ := 1
  μv := 1
  βhd := 3
  βhz := 5
  βvd := 2
  βvz := 1
  γd := 1
  γz := 1
  βs := 0
  νd := 1
  νz := 1
  kd := 1
  kz := 1

/-- `R_d = 1 · (2/1) · (3/2) = 3`, so `ρ_d = √3`. -/
theorem dengueNumber_testModel : testModel.dengueNumber = 3 := by
  norm_num [Model.dengueNumber, testModel]

/-- With no sexual transmission the Zika number is `√10 / 2`. -/
theorem zikaNumber_testModel : testModel.zikaNumber = √10 / 2 := by
  norm_num [Model.zikaNumber, testModel]

/-- The instance of `zikaNumber_quadratic` on this model. -/
theorem zikaNumber_quadratic_testModel :
    testModel.zikaNumber ^ 2 -
        testModel.βs / (testModel.μ + testModel.γz) * testModel.zikaNumber -
      testModel.Nv / testModel.Nh * (testModel.βvz / testModel.μv) *
        (testModel.βhz / (testModel.μ + testModel.γz)) = 0 :=
  zikaNumber_quadratic testModel (by norm_num [testModel])

/-- Its value: `R_z² = 5/2`. -/
theorem zikaNumber_sq_testModel : testModel.zikaNumber ^ 2 = 5 / 2 := by
  rw [zikaNumber_testModel, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- **The Zika-only equilibrium conditions are satisfiable.** On `testModel`, `I_z = 1/4` with
`S_h = 1/2`, `R_z = 1/4`, `S_v = 4/5` and `I_zv = 1/5`. -/
theorem zikaOnlyEquilibrium_testModel :
    ZikaOnlyEquilibrium testModel (1 / 2) (1 / 4) (1 / 4) (4 / 5) (1 / 5) where
  infected_pos := by norm_num
  susceptible_human := by norm_num [testModel]
  recovered_human := by norm_num [testModel]
  susceptible_vector := by norm_num [testModel]
  infected_vector := by norm_num [testModel]
  human_total := by norm_num [testModel]
  vector_total := by norm_num [testModel]

/-- Without altered vector infectivity or antibody-dependent enhancement, both invasion
factors are `1` on that equilibrium and the dengue invasion number is the dengue number. -/
theorem dengueInvasionNumber_testModel :
    vectorFactorDengue testModel (1 / 4) (4 / 5) (1 / 5) = 1 ∧
      humanFactorDengue testModel (1 / 2) (1 / 4) (1 / 4) (1 / 5) = 1 ∧
      dengueInvasionNumber testModel (1 / 2) (1 / 4) (1 / 4) (4 / 5) (1 / 5) = 3 := by
  refine ⟨vectorFactorDengue_eq_one zikaOnlyEquilibrium_testModel rfl (by norm_num [testModel])
      (by norm_num [testModel]),
    humanFactorDengue_eq_one zikaOnlyEquilibrium_testModel rfl (by norm_num [testModel])
      (by norm_num [testModel]) (by norm_num [testModel]), ?_⟩
  rw [dengueInvasionNumber_eq_dengueNumber zikaOnlyEquilibrium_testModel rfl rfl
    (by norm_num [testModel]) (by norm_num [testModel]) (by norm_num [testModel])
    (by norm_num [testModel]) (by norm_num [testModel]), dengueNumber_testModel]

end DomainsTest.Biology.Epidemiology.DengueZikaCoinfection
