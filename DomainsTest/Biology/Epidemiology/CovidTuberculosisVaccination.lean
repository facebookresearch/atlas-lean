/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CovidTuberculosisVaccination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Domains.Biology.Epidemiology.CovidTuberculosisVaccination

private noncomputable def exampleParams : Params where
  π := 10
  μ := 1
  β := 4
  σ := 1
  ν := 1
  ω := 0
  κ := 1
  δ := 0
  γa := 0
  γs := 0
  η := 1
  ψ := 1 / 2
  ε := 1 / 2

example : exampleParams.Valid := by
  norm_num [Params.Valid, exampleParams, Set.mem_Icc, Set.mem_Ioo]

example : dfe exampleParams = ![5, 5, 0, 0, 0, 0] := by
  norm_num [dfe, exampleParams]

example : population (dfe exampleParams) = 10 := by
  norm_num [population, dfe, exampleParams, Fin.sum_univ_succ]

example : field exampleParams (dfe exampleParams) = 0 := by
  ext i
  fin_cases i <;> norm_num [field, force, population, dfe, exampleParams, Fin.sum_univ_succ]

example : unvaccinatedR0 exampleParams = 2 ∧ controlR0 exampleParams = 3 / 2 ∧
    coverage exampleParams = 1 / 2 ∧ criticalCoverage exampleParams = 1 := by
  norm_num [unvaccinatedR0, controlR0, coverage, criticalCoverage, exampleParams, k3, k5, k6]

-- The factor k₇=2 distinguishes the corrected constant -4 from the printed -2.
example : m2 exampleParams = 2 ∧ m1 exampleParams = 4 ∧ m0 exampleParams = -4 := by
  norm_num [m2, m1, m0, endemicQ, unvaccinatedR0, controlR0, exampleParams, k3, k5, k6, k7]

example : controlR0 {exampleParams with ν := 0} = unvaccinatedR0 exampleParams := by
  norm_num [controlR0, unvaccinatedR0, exampleParams, k3, k5, k6]

-- The tuberculosis latent exit is σ+μ+γL=5, whereas the printed μ+δ+γL=4.
private def tuberculosisParams : TBParams where
  π := 10
  μ := 1
  β := 10
  σ := 2
  δ := 1
  γL := 2
  γA := 3
  κ := 0

example : tbR0 tuberculosisParams = 4 / 5 := by
  norm_num [tbR0, tuberculosisParams]

private noncomputable def interiorParams : Params :=
  {exampleParams with π := 20, γa := 1, γs := 2, η := 1 / 3, ψ := 1 / 4}

private def interiorState : State := ![4, 3, 2, 1, 2, 1]

example : interiorParams.Valid := by
  norm_num [Params.Valid, interiorParams, exampleParams, Set.mem_Icc, Set.mem_Ioo]

example : population interiorState = 13 ∧ force interiorParams interiorState = 28 / 39 := by
  norm_num [population, force, interiorState, interiorParams, exampleParams, Fin.sum_univ_succ]

-- Positive coordinates, with N=13 below the population cap 20.
-- Unequal infectious shares and recovery rates pin all six differential equations.
example : field interiorParams interiorState =
    ![395 / 39, -1 / 13, -2 / 39, -1 / 2, -11 / 2, 3] := by
  ext i
  fin_cases i <;> norm_num [field, force, population, interiorState,
    interiorParams, exampleParams, Fin.sum_univ_succ]

example : tbDfe tuberculosisParams = ![10, 0, 0, 0] := by
  norm_num [tbDfe, tuberculosisParams]

example : tbField tuberculosisParams (tbDfe tuberculosisParams) = 0 := by
  ext i
  fin_cases i <;> norm_num [tbField, tbForce, tbDfe, tuberculosisParams, Fin.sum_univ_succ]

example : tbForce tuberculosisParams ![4, 1, 2, 3] = 2 ∧
    tbField tuberculosisParams ![4, 1, 2, 3] = ![-2, 3, -8, 5] := by
  constructor
  · norm_num [tbForce, tuberculosisParams, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> norm_num [tbField, tbForce, tuberculosisParams, Fin.sum_univ_succ]

#print axioms endemicPolynomial_eq_balance
