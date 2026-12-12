/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.ContinentIsland.Dynamics
import Mathlib.Tactic.NormNum

/-! # Regression checks of linkage, equilibria, and the stability thresholds -/

open Domains.Biology.PopulationGenetics.ContinentIsland
open Matrix

private noncomputable def interiorState : State := ![(1 / 2 : ℝ), 1 / 4, 1 / 16]
private def migrationRates : Rates := ⟨1, 2, 3, 4⟩

-- Unequal marginals and nonzero LD distinguish the four gamete coordinates.
example : gametes interiorState (true, true) = 3 / 16 ∧
    gametes interiorState (true, false) = 5 / 16 ∧
    gametes interiorState (false, true) = 1 / 16 ∧
    gametes interiorState (false, false) = 7 / 16 := by
  norm_num [gametes, interiorState]

-- Nonzero migration and recombination distinguish the LD source term and the two selection rates.
example : field migrationRates interiorState 0 = -9 / 8 ∧
    field migrationRates interiorState 1 = -5 / 16 ∧
    field migrationRates interiorState 2 = 0 := by
  norm_num [field, migrationRates, interiorState]

-- The two LD/allele cross derivatives are different; transposing the matrix would fail.
example : jacobian migrationRates interiorState 2 0 = 5 / 8 ∧
    jacobian migrationRates interiorState 2 1 = 5 / 4 ∧
    jacobian migrationRates interiorState 0 2 = 2 ∧
    jacobian migrationRates interiorState 1 2 = 1 := by
  norm_num [jacobian, migrationRates, interiorState]

private def edgeRates : Rates := ⟨2, 3, 1, 0⟩

-- Marginal equilibria use their own denominators; complete linkage keeps nonzero D.
example : firstEdge edgeRates 0 = 1 / 2 ∧ firstEdge edgeRates 1 = 0 ∧
    secondEdge edgeRates 0 = 0 ∧ secondEdge edgeRates 1 = 2 / 3 ∧
    couplingEdge edgeRates 0 = 4 / 5 ∧ couplingEdge edgeRates 1 = 4 / 5 ∧
    couplingEdge edgeRates 2 = 4 / 25 := by
  norm_num [firstEdge, secondEdge, couplingEdge, edgeRates]

private noncomputable def repulsion : State := ![(1 / 2 : ℝ), 1 / 2, -1 / 4]

-- Presence of both island alleles need not mean presence of their joint haplotype.
example : Feasible repulsion ∧ gametes repulsion (true, true) = 0 ∧
    0 < repulsion 0 ∧ 0 < repulsion 1 ∧ IsEquilibrium ⟨1, 1, 0, 0⟩ repulsion := by
  refine ⟨(feasible_iff_gametes _).2 ?_, by norm_num [gametes, repulsion],
    by norm_num [repulsion], by norm_num [repulsion], repulsion_equilibrium 1⟩
  rintro ⟨i, j⟩
  cases i <;> cases j <;> norm_num [gametes, repulsion]

-- The fixed-recombination endpoint has a global result despite a zero eigenvalue.
example : Stable ⟨1, 2, 3, 0⟩ continent ∧ ¬ (jacobian ⟨1, 2, 3, 0⟩ continent).IsHurwitz := by
  refine ⟨continent_global_stable _ (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [continent_hurwitz_iff _ (by norm_num)]
  norm_num [continentThreshold]

-- The second edge has a nonempty strict stability window for these parameters.
example : secondThreshold ⟨1, 2, 0, 3⟩ = 4 / 3 ∧
    (jacobian ⟨1, 2, 3 / 2, 3⟩ (secondEdge ⟨1, 2, 3 / 2, 3⟩)).IsHurwitz := by
  refine ⟨by norm_num [secondThreshold], ?_⟩
  rw [secondEdge_hurwitz_iff _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [secondThreshold]

-- At zero recombination with equal selection, the transverse roots are zero and positive.
example : secondRoots ⟨2, 2, 1, 0⟩ = (0, 2) := by
  rw [secondRoots_zero_recombination _ (by norm_num) rfl]
  norm_num
