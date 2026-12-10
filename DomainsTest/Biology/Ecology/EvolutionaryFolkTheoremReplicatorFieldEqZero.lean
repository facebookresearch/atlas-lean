/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
import Domains.Biology.Ecology.EvolutionaryFolkTheoremReplicatorFieldEqZero
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Folk theorem (a) on two-strategy games

In a game with an interior Nash equilibrium at half-half, the equilibrium is a rest point
while a skewed state is not. In the Prisoner's Dilemma, mutual defection is a Nash
equilibrium on the boundary and hence a rest point, whereas mutual cooperation is a rest
point that is not Nash.
-/

open Matrix
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

namespace DomainsTest.Biology.Ecology.EvolutionaryFolkTheoremReplicatorFieldEqZero

private def hawkDove : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 0, 1]
private noncomputable def halfHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def skewed : Fin 2 → ℝ := ![3 / 4, 1 / 4]
private def prisonersDilemma : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 5, 1]
private def defect : Fin 2 → ℝ := ![0, 1]
private def cooperate : Fin 2 → ℝ := ![1, 0]

private theorem halfHalf_mem : halfHalf ∈ simplex (Fin 2) := by
  refine ⟨fun i => ?_, by norm_num [halfHalf, Fin.sum_univ_two]⟩
  fin_cases i <;> norm_num [halfHalf]

private theorem halfHalf_nash : IsNash hawkDove halfHalf :=
  isNash_iff_forall_pure_payoff_le.mpr ⟨halfHalf_mem, fun i => by
    fin_cases i <;>
      norm_num [hawkDove, halfHalf, mulVec, dotProduct, Fin.sum_univ_two]⟩

-- The interior Nash equilibrium is a rest point, by the theorem ...
example : replicatorField hawkDove halfHalf = 0 :=
  Domains.Biology.Ecology.EvolutionaryFolkTheorem.replicatorField_eq_zero_of_isNash halfHalf_nash

-- ... and by direct computation.
example : replicatorField hawkDove halfHalf = 0 := by
  funext i
  fin_cases i <;>
    norm_num [replicatorField_apply, hawkDove, halfHalf, mulVec, dotProduct,
      Fin.sum_univ_two]

-- A skewed state is not a rest point, so the instance is non-degenerate.
example : replicatorField hawkDove skewed ≠ 0 := by
  intro hcon
  have h0 := congrFun hcon 0
  norm_num [replicatorField_apply, hawkDove, skewed, mulVec, dotProduct,
    Fin.sum_univ_two] at h0

private theorem defect_mem : defect ∈ simplex (Fin 2) := by
  refine ⟨fun i => ?_, by norm_num [defect, Fin.sum_univ_two]⟩
  fin_cases i <;> norm_num [defect]

private theorem defect_nash : IsNash prisonersDilemma defect :=
  isNash_iff_forall_pure_payoff_le.mpr ⟨defect_mem, fun i => by
    fin_cases i <;>
      norm_num [prisonersDilemma, defect, mulVec, dotProduct, Fin.sum_univ_two]⟩

-- The boundary Nash equilibrium is a rest point, by the theorem ...
example : replicatorField prisonersDilemma defect = 0 :=
  Domains.Biology.Ecology.EvolutionaryFolkTheorem.replicatorField_eq_zero_of_isNash defect_nash

-- ... and by direct computation.
example : replicatorField prisonersDilemma defect = 0 := by
  funext i
  fin_cases i <;>
    norm_num [replicatorField_apply, prisonersDilemma, defect, mulVec, dotProduct,
      Fin.sum_univ_two]

-- Mutual cooperation is a rest point but not Nash, so the hypothesis matters.
example : replicatorField prisonersDilemma cooperate = 0 ∧
    ¬ IsNash prisonersDilemma cooperate := by
  constructor
  · funext i
    fin_cases i <;>
      norm_num [replicatorField_apply, prisonersDilemma, cooperate, mulVec, dotProduct,
        Fin.sum_univ_two]
  · intro h
    have hle := (isNash_iff_forall_pure_payoff_le.mp h).2 1
    norm_num [prisonersDilemma, cooperate, mulVec, dotProduct, Fin.sum_univ_two] at hle

end DomainsTest.Biology.Ecology.EvolutionaryFolkTheoremReplicatorFieldEqZero
