/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.TwoPatchStreamHarvest
import Mathlib.Tactic.NormNum

open TwoPatchStreamHarvest

private def exampleStream : Stream := ⟨1, 1, 1, 2, 5, 5, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

-- At the downstream-only allocation the drift exactly offsets the difference in harvest.
example : exampleStream.IsEquilibrium 0 (4, 4) := by
  norm_num [Stream.IsEquilibrium, exampleStream]

example : ¬ exampleStream.IsEquilibrium 1 (4, 4) := by
  norm_num [Stream.IsEquilibrium, exampleStream]

-- Recover the selected equilibrium from the equations rather than a closed-form definition.
example : exampleStream.equilibrium 0 = (4, 4) := by
  have ha := (exampleStream.equilibria (θ := 0) (by constructor <;> norm_num)
    (by norm_num [exampleStream])).2.2 (4, 4) (by norm_num) (by norm_num)
  exact ((ha.mp (by norm_num [Stream.IsEquilibrium, exampleStream])).resolve_left
    (by intro h; have := congrArg Prod.fst h; norm_num at this)).symm

private def tieStream : Stream := ⟨1, 3, 1, 2, 6, 6, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

-- At the switching growth rate the two endpoint biomasses agree, despite downstream drift.
example : tieStream.biomass 0 = tieStream.biomass 1 := by
  exact ((tieStream.biomass_maximizing_allocation rfl (θ := 0)
    (by constructor <;> norm_num)).2.2 (by norm_num [tieStream])).2

example : tieStream.lowerGrowth = 3 ∧ tieStream.upperGrowth = 9 := by
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [Stream.lowerGrowth, Stream.upperGrowth, tieStream, hs]

private def fastStream : Stream :=
  { tieStream with r₁ := 12, r₂ := 12, H := 1, H_pos := by norm_num }

-- High growth and strong drift select downstream-only harvest for both objectives.
example : IsMaxOn fastStream.harvestYield (Set.Icc 0 1) 0 ∧
    IsMaxOn fastStream.biomass (Set.Icc 0 1) 0 := by
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  apply (fastStream.yield_maximizing_allocation rfl (by
    norm_num [Stream.upperGrowth, fastStream, tieStream, hs])).2.2
  norm_num [fastStream, tieStream]

-- The weak persistence boundary is included in the homogeneous endpoint comparison.
private def boundaryStream : Stream :=
  { exampleStream with r₁ := 2, r₂ := 2, H := 3, H_pos := by norm_num }

example : boundaryStream.biomass 0 ≤ boundaryStream.biomass 1 := by
  exact (boundaryStream.biomass_maximizing_allocation rfl (θ := 0)
    (by constructor <;> norm_num)).2.1 (by norm_num [boundaryStream, exampleStream])
      (by norm_num [boundaryStream, exampleStream])

-- Here rcrit = 16 but the switch is at 15, so neither branch below can use r ≥ rcrit.
private def largeBudget (r : ℝ) : Stream :=
  { exampleStream with r₁ := r, r₂ := r, H := 24, H_pos := by norm_num }

example {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (largeBudget 15).biomass θ ≤ (largeBudget 15).biomass 0 ∧
      (largeBudget 15).biomass 0 = (largeBudget 15).biomass 1 := by
  exact ((largeBudget 15).biomass_maximizing_allocation rfl hθ).2.2 (by
    norm_num [largeBudget, exampleStream])

example {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (largeBudget (31 / 2)).biomass θ ≤ (largeBudget (31 / 2)).biomass 0 := by
  exact ((largeBudget (31 / 2)).biomass_maximizing_allocation rfl hθ).1 (by
    norm_num [largeBudget, exampleStream])
