/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionLevinMiettinen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

private noncomputable def weights : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def exposure : Fin 2 → ℝ := ![1 / 4, 3 / 4]
private noncomputable def unexposed : Fin 2 → ℝ := ![1 / 8, 5 / 8]
private noncomputable def exposed : Fin 2 → ℝ := ![3 / 8, 7 / 8]

-- Calculate the case prevalence independently in two ways: from the case masses,
-- and from the marginal exposure prevalence and the ratio of conditional risks.
example :
    let Pe := ∑ z, weights z * exposure z
    let A := ∑ z, weights z * exposure z * exposed z
    let U := ∑ z, weights z * (1 - exposure z) * unexposed z
    let RR := (A / Pe) / (U / (1 - Pe))
    Pe = 1 / 2 ∧ A = 3 / 8 ∧ U = 1 / 8 ∧ RR = 3 ∧
      A / (A + U) = 3 / 4 ∧ Pe * RR / (Pe * RR + 1 - Pe) = 3 / 4 := by
  norm_num [Fin.sum_univ_two, weights, exposure, unexposed, exposed]

-- The two PAF expressions have the same independently calculated value.
example :
    let Pe : ℝ := 1 / 2
    let RR : ℝ := 3
    let Pc : ℝ := 3 / 4
    Pe * (RR - 1) / (1 + Pe * (RR - 1)) = 1 / 2 ∧ Pc * (RR - 1) / RR = 1 / 2 := by
  norm_num

-- This test-local calculation expands the exposed formulas only for the fixture.
private theorem crude_paf_quantities_eq {𝒵 : Type*} [Fintype 𝒵] (pz e r₀ r₁ : 𝒵 → ℝ) :
    let Pe := ∑ z, pz z * e z
    let A := ∑ z, pz z * e z * r₁ z
    let U := ∑ z, pz z * (1 - e z) * r₀ z
    let RR := (A / Pe) / (U / (1 - Pe))
    let Pc := A / (A + U)
    exposurePrevalence pz e = Pe ∧
      riskExposed pz e r₁ = A / Pe ∧ riskUnexposed pz e r₀ = U / (1 - Pe) ∧
      crudeRR pz e r₀ r₁ = RR ∧ casePrevalence pz e r₀ r₁ = Pc ∧
      levin (exposurePrevalence pz e) (crudeRR pz e r₀ r₁) = Pe * (RR - 1) / (1 + Pe * (RR - 1)) ∧
      miettinen (casePrevalence pz e r₀ r₁) (crudeRR pz e r₀ r₁) = Pc * (RR - 1) / RR := by
  have hObserved : observedRisk pz e r₀ r₁ =
      (∑ z, pz z * e z * r₁ z) + (∑ z, pz z * (1 - e z) * r₀ z) := by
    simp only [observedRisk, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  simp only [hObserved, exposurePrevalence, riskExposed, riskUnexposed, crudeRR, casePrevalence,
    levin, miettinen, eq_self, and_self]

-- Check the public API against the independently calculated values above.
private theorem api_values :
    exposurePrevalence weights exposure = 1 / 2 ∧
      riskExposed weights exposure exposed = 3 / 4 ∧
      riskUnexposed weights exposure unexposed = 1 / 4 ∧
      crudeRR weights exposure unexposed exposed = 3 ∧
      casePrevalence weights exposure unexposed exposed = 3 / 4 ∧
      levin (exposurePrevalence weights exposure) (crudeRR weights exposure unexposed exposed) =
        1 / 2 ∧
      miettinen (casePrevalence weights exposure unexposed exposed)
        (crudeRR weights exposure unexposed exposed) = 1 / 2 := by
  have h := crude_paf_quantities_eq weights exposure unexposed exposed
  norm_num [Fin.sum_univ_two, weights, exposure, unexposed, exposed] at h
  exact h

-- Both parts are available to clients without unfolding any ATLAS definitions.
example : levin (1 / 2) 3 = miettinen ((1 / 2) * 3 / ((1 / 2) * 3 + 1 - 1 / 2)) 3 :=
  (levin_eq_miettinen (𝒵 := Fin 2)).1 (1 / 2) 3 (by norm_num) (by norm_num) (by norm_num)

example :
    casePrevalence weights exposure unexposed exposed =
      exposurePrevalence weights exposure * crudeRR weights exposure unexposed exposed /
        (exposurePrevalence weights exposure * crudeRR weights exposure unexposed exposed + 1 -
          exposurePrevalence weights exposure) := by
  have hexp : 0 < riskExposed weights exposure exposed := by rw [api_values.2.1]; norm_num
  have hunexp : 0 < riskUnexposed weights exposure unexposed := by
    rw [api_values.2.2.1]
    norm_num
  refine levin_eq_miettinen.2 weights exposure unexposed exposed ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hexp hunexp
  · intro z
    fin_cases z <;> norm_num [weights]
  · norm_num [Fin.sum_univ_two, weights]
  all_goals
    intro z
    fin_cases z <;> norm_num [exposure, unexposed, exposed]
