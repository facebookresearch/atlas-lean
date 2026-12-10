/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.Process.SingleEffectEvaporator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhyslibExt.Thermodynamics.SteadyEnergyPorts

/-!
# Single-effect evaporator checks

Solve the scalar balances independently for a preheated feed, a colder feed, and equal
solids fractions. Check the first-law residual directly for sufficient and insufficient
steam in the colder feed case. A separate client uses the public evaporator theorem.
-/

open Engineering.Process.Evaporation
open ExergyAndLosses (energyResidual energyResidual_single_inlet_two_outlets)

-- The feed contains 2 units of solids. At fraction 2/3, 3 units of liquid remain and 9 evaporate.
-- With no sensible duty, 45 units of heat require 15 units of steam, attaining the economy bound.
example {P V S : ℝ} (hmass : 12 = P + V) (hsolids : 12 * (1 / 6 : ℝ) = P * (2 / 3))
    (hheat : S * 3 = V * 5) :
    P = 3 ∧ V = 9 ∧ S = 15 ∧ 0 < V ∧ 0 < S ∧ V / S = (3 : ℝ) / 5 := by
  have hP : P = 3 := by linarith only [hsolids]
  have hV : V = 9 := by linarith only [hmass, hP]
  have hS : S = 15 := by linarith only [hheat, hV]
  norm_num [hP, hV, hS]

-- The pure product is the upper endpoint of the fraction range. Heating the feed from 97 to
-- 100 costs 72 extra heat units, giving 117 units of duty and 39 units of steam.
example {P V S : ℝ} (hmass : 12 = P + V) (hsolids : 12 * (1 / 4 : ℝ) = P * 1)
    (hheat : S * 3 = V * 5 + 12 * 2 * (100 - 97)) :
    P = 3 ∧ V = 9 ∧ S = 39 ∧ 0 < V ∧ 0 < S ∧ V / S = (3 : ℝ) / 13 ∧ V / S < 3 / 5 := by
  have hP : P = 3 := by linarith only [hsolids]
  have hV : V = 9 := by linarith only [hmass, hP]
  have hS : S = 39 := by linarith only [hheat, hV]
  norm_num [hP, hV, hS]

-- Equal fractions leave all 12 units in the liquid. With the feed already at boiling,
-- no steam is needed and there is no economy ratio to compute.
example {P V S : ℝ} (hmass : 12 = P + V) (hsolids : 12 * (1 / 2 : ℝ) = P * (1 / 2))
    (hheat : S * 3 = V * 5 + 12 * 2 * (100 - 100)) : P = 12 ∧ V = 0 ∧ S = 0 := by
  have hP : P = 12 := by linarith only [hsolids]
  have hV : V = 0 := by linarith only [hmass, hP]
  have hS : S = 0 := by linarith only [hheat, hV]
  exact ⟨hP, hV, hS⟩

-- With the liquid at boiling as reference, the feed contributes 12 × (−6) = −72,
-- the liquid outlet 3 × 0 = 0, and the vapour outlet 9 × 5 = 45. Steam contributes
-- 117 at S = 39 and 114 at S = 38, so the residuals are 0 and −3, respectively.
example :
    energyResidual (fun _ : Fin 1 => 39 * 3) 0 (fun _ : Fin 1 => 12) (fun _ : Fin 1 => -6)
      (fun i : Fin 2 => if i = 0 then 3 else 9) (fun i : Fin 2 => if i = 0 then 0 else 5) = 0 ∧
    energyResidual (fun _ : Fin 1 => 38 * 3) 0 (fun _ : Fin 1 => 12) (fun _ : Fin 1 => -6)
      (fun i : Fin 2 => if i = 0 then 3 else 9) (fun i : Fin 2 => if i = 0 then 0 else 5) = -3 := by
  constructor <;> rw [energyResidual_single_inlet_two_outlets] <;> norm_num

-- Use the public theorem to recover the independently computed solution.
example :
    (3 : ℝ) = 12 * (1 / 4) / 1 ∧ (9 : ℝ) = 12 * (1 - (1 / 4) / 1) ∧
      (39 : ℝ) = (9 * 5 + 12 * 2 * (100 - 97)) / 3 ∧ 0 < (9 : ℝ) ∧ 0 < (39 : ℝ) ∧
      (9 : ℝ) / 39 ≤ 3 / 5 := by
  obtain ⟨hproduct, hvapour, hvapour_pos, _, hbalance, hresults⟩ := single_effect_evaporator
    (F := 12) (P := 3) (V := 9) (S := 39) (xF := 1 / 4) (xP := 1)
    (Ls := 3) (Lv := 5) (cp := 2) (Tb := 100) (TF := 97)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlt : (1 / 4 : ℝ) < 1 := by norm_num
  have hvpos := hvapour_pos hlt
  have henergy := hbalance.mpr (by norm_num)
  obtain ⟨hsteam, hsteam_pos, heconomy⟩ := hresults henergy
  have hspos := hsteam_pos hlt
  exact ⟨hproduct, hvapour, hsteam, hvpos, hspos, heconomy hspos⟩
