/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinCrudeRREqCausalPAF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Levin's formula without confounding -/

namespace DomainsTest.Biology.StatisticalGenetics.PopulationAttributableFractionLevinCrudeRREqCausalPAF

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
open Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinCrudeRREqCausalPAF
open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted
  (causalPAF exposurePrevalence levin observedRisk)

private noncomputable def weights : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def exposure : Fin 2 → ℝ := ![1 / 4, 3 / 4]
private noncomputable def unexposed : Fin 2 → ℝ := ![1 / 4, 1 / 4]
private noncomputable def exposed : Fin 2 → ℝ := ![1 / 2, 3 / 4]

-- The fixture has varying exposure across strata and constant baseline risk. Check the
-- prevalence, the case masses, the crude risk ratio, and the no-confounding equation.
example :
    let Pe := ∑ z, weights z * exposure z
    let A := ∑ z, weights z * exposure z * exposed z
    let U := ∑ z, weights z * (1 - exposure z) * unexposed z
    let E := ∑ z, weights z * exposure z * unexposed z
    exposure 0 ≠ exposure 1 ∧ Pe = 1 / 2 ∧ A = 11 / 32 ∧ U = 1 / 8 ∧ E = 1 / 8 ∧
      (A / Pe) / (U / (1 - Pe)) = 11 / 4 ∧ E / Pe = U / (1 - Pe) := by
  norm_num [Fin.sum_univ_two, weights, exposure, unexposed, exposed]

-- Levin's formula at the fixture's prevalence and crude risk ratio is 7 / 15.
example : (1 / 2 : ℝ) * (11 / 4 - 1) / (1 + 1 / 2 * (11 / 4 - 1)) = 7 / 15 := by
  norm_num

-- Check the public API against the independently calculated values above.
private theorem api_values :
    exposurePrevalence weights exposure = 1 / 2 ∧
      riskExposed weights exposure exposed = 11 / 16 ∧
      riskUnexposed weights exposure unexposed = 1 / 4 ∧
      crudeRR weights exposure unexposed exposed = 11 / 4 ∧
      levin (exposurePrevalence weights exposure)
        (crudeRR weights exposure unexposed exposed) = 7 / 15 ∧
      causalPAF weights exposure unexposed exposed = 7 / 15 := by
  norm_num [exposurePrevalence, riskExposed, riskUnexposed, crudeRR, levin, causalPAF,
    observedRisk, Fin.sum_univ_two, weights, exposure, unexposed, exposed]

-- Levin's formula with the crude risk ratio equals the causal PAF on the fixture.
private theorem fixture_levin_eq_paf :
    levin (exposurePrevalence weights exposure)
      (crudeRR weights exposure unexposed exposed) =
      causalPAF weights exposure unexposed exposed := by
  have hunexp : 0 < riskUnexposed weights exposure unexposed := by
    rw [api_values.2.2.1]
    norm_num
  have hnoconf : (∑ z, weights z * exposure z * unexposed z) /
      exposurePrevalence weights exposure =
      riskUnexposed weights exposure unexposed := by
    norm_num [exposurePrevalence, riskUnexposed, Fin.sum_univ_two, weights, exposure, unexposed]
  refine levin_crudeRR_eq_causalPAF weights exposure unexposed exposed ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hunexp hnoconf
  · intro z
    fin_cases z <;> norm_num [weights]
  · norm_num [Fin.sum_univ_two, weights]
  all_goals
    intro z
    fin_cases z <;> norm_num [exposure, unexposed, exposed]

-- The causal PAF on the fixture is 7 / 15 by way of the theorem.
example : causalPAF weights exposure unexposed exposed = 7 / 15 := by
  have hlevin := api_values.2.2.2.2.1
  rw [← fixture_levin_eq_paf]
  exact hlevin

private noncomputable def p₃ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
private noncomputable def e₃ : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
private noncomputable def r₀₃ : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
private noncomputable def r₁₃ : Fin 3 → ℝ := ![1 / 2, 3 / 4, 1]

-- Baseline risks vary, but their means in the exposed and unexposed groups both equal 1/3.
-- The counterfactual risk is 1/3 and the observed risk is 7/12, giving a causal PAF of 3/7.
example : causalPAF p₃ e₃ r₀₃ r₁₃ = 3 / 7 := by
  have hbase : riskUnexposed p₃ e₃ r₀₃ = 1 / 3 := by
    norm_num [riskUnexposed, exposurePrevalence, Fin.sum_univ_succ, p₃, e₃, r₀₃]
  have hmean : (∑ z, p₃ z * e₃ z * r₀₃ z) / exposurePrevalence p₃ e₃ =
      riskUnexposed p₃ e₃ r₀₃ := by
    rw [hbase]
    norm_num [exposurePrevalence, Fin.sum_univ_succ, p₃, e₃, r₀₃]
  have heq := levin_crudeRR_eq_causalPAF p₃ e₃ r₀₃ r₁₃
    (by intro z; fin_cases z <;> norm_num [p₃]) (by norm_num [Fin.sum_univ_succ, p₃])
    (by intro z; fin_cases z <;> norm_num [e₃]) (by intro z; fin_cases z <;> norm_num [e₃])
    (by intro z; fin_cases z <;> norm_num [r₀₃]) (by intro z; fin_cases z <;> norm_num [r₀₃])
    (by intro z; fin_cases z <;> norm_num [r₁₃]) (by intro z; fin_cases z <;> norm_num [r₁₃])
    (by rw [hbase]; norm_num) hmean
  rw [← heq]
  norm_num [levin, crudeRR, riskExposed, riskUnexposed, exposurePrevalence,
    Fin.sum_univ_succ, p₃, e₃, r₀₃, r₁₃]

end DomainsTest.Biology.StatisticalGenetics.PopulationAttributableFractionLevinCrudeRREqCausalPAF
