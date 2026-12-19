/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.DistortionBottlenecks.Derivatives
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Asymmetric two-sector bottleneck fixtures -/

open Matrix Domains.Economics.InputOutput.DistortionBottlenecks

private noncomputable def network : Economy (Fin 2) where
  α := fun _ => 1 / 2
  G := !![0, 1; 0, 1]
  v := ![1, 0]
  labor_pos := by intro i; norm_num
  labor_le_one := by intro i; norm_num
  input_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  input_sum := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
  demand_nonneg := by intro i; fin_cases i <;> norm_num
  demand_sum := by norm_num [Fin.sum_univ_two]

private noncomputable def φ : Fin 2 → ℝ := fun _ => 1 / 2
private noncomputable def k : Fin 2 → ℝ := fun _ => Real.log (1 / 2)
private noncomputable def kC : ℝ := Real.log (1 / 3)

private theorem inputs_network : inputs network = !![0, 1 / 2; 0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [inputs, diagonal_mul, network]

private theorem sales_matrix : salesMatrix network φ = !![2, 0; -1 / 2, 3 / 2] := by
  rw [salesMatrix, inputs_network]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [φ, diagonal_apply]

private theorem sales_inverse : (salesMatrix network φ)⁻¹ = !![1 / 2, 0; 1 / 6, 2 / 3] := by
  apply Matrix.inv_eq_right_inv
  rw [sales_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two, one_apply]

private theorem sales_unit : IsUnit (salesMatrix network φ) := by
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [sales_matrix, isUnit_iff_ne_zero]
  norm_num [Matrix.det_fin_two]

private theorem prices_inverse : leontief network = !![1, 1; 0, 2] := by
  unfold leontief
  apply Matrix.inv_eq_right_inv
  rw [inputs_network, sub_mul, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sub_apply, mul_apply, Fin.sum_univ_two, one_apply]

private theorem demand_one : demand network φ 1 = 1 / 6 := by
  rw [demand, sales_inverse]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, network]

private theorem supply_one : supply network φ 1 = 1 / 3 := by
  rw [supply, sales_inverse]
  norm_num [vecMul, dotProduct, Fin.sum_univ_two, network]

private theorem labor_half : laborWedge network φ = 1 / 3 := by
  rw [laborWedge, demand, sales_inverse]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, network]

private theorem beta_one : influence network 1 = 1 := by
  rw [influence, prices_inverse]
  norm_num [vecMul, dotProduct, Fin.sum_univ_two, network]

private noncomputable def accounts : Accounts network φ k kC where
  consumption := 1
  labor := 1
  realWage := 1 / 3
  sales := ![1, 1 / 3]
  laborBySector := ![3 / 4, 1 / 4]
  relativeLogPrice := 0
  consumption_pos := by norm_num
  labor_pos := by norm_num
  wage_pos := by norm_num
  distortion_pos := by intro i; norm_num [φ]
  clearing := by
    intro i
    rw [inputs_network]
    fin_cases i <;> norm_num [φ, network, Fin.sum_univ_two]
  labor_clearing := by norm_num [Fin.sum_univ_two]
  labor_share := by intro i; fin_cases i <;> norm_num [φ, network]
  price_eq := by
    rw [mulVec_zero]
    change (0 : Fin 2 → ℝ) = k - k
    rw [sub_self]
  logRealWage_eq := by simp [kC]

-- The paper's printed row would give zero instead of a positive demand response.
example : demand network φ 1 = 1 / 6 ∧ (network.v ᵥ* (salesMatrix network φ)⁻¹) 1 = 0 := by
  refine ⟨demand_one, ?_⟩
  rw [sales_inverse]
  norm_num [vecMul, dotProduct, Fin.sum_univ_two, network]

-- This is not only a matrix identity: the same column gives scaled equilibrium sales.
example : demand network φ 1 = φ 1 * accounts.sales 1 / accounts.consumption :=
  congrFun (demand_eq_sales accounts sales_unit) 1

-- The closed form gives the log of actual consumption per unit labor.
example : logEfficiency network k kC φ = 0 := by
  rw [logEfficiency_eq_accounts accounts sales_unit]
  norm_num [accounts]

-- The log-coordinate perturbation does not change the other sector's distortion.
example : logShock φ 1 (Real.log 2) 0 = 1 / 2 ∧ logShock φ 1 (Real.log 2) 1 = 2 := by
  norm_num [logShock, φ, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

-- Away from efficiency, labor and TFP elasticities differ and neither is the influence itself.
example : HasDerivAt (fun t => Real.log (laborWedge network (logShock φ 1 t)))
      (1 / 3) (Real.log (1 / 2)) ∧
    HasDerivAt (fun t => logEfficiency network k kC (logShock φ 1 t))
      (2 / 3) (Real.log (1 / 2)) := by
  have h := supply_demand_bottleneck_measures accounts sales_unit (1 : Fin 2)
  dsimp only at h
  rw [labor_half, supply_one, demand_one, beta_one] at h
  norm_num [φ] at h ⊢
  exact h

-- At the efficient benchmark demand agrees with influence, while supply is all ones.
example : supply network (fun _ => 1) 1 = 1 ∧ demand network (fun _ => 1) 1 = 1 ∧
    laborWedge network (fun _ => 1) = 1 := by
  obtain ⟨hs, hd, hl⟩ := efficient_bottlenecks network
  exact ⟨congrFun hs 1, (congrFun hd 1).trans beta_one, hl⟩
