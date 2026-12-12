/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.GeneSpinIsingMeanField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open GeneSpinIsing Real

-- Four degree-two sites give total degree eight when m = 1. With no field and no
-- coupling all sixteen configurations have weight one.
example : partitionFunction 1 (fun _ : Fin 4 => 2) 3 0 (1 / 7) 0 = 16 := by
  rw [partitionFunction_eq (N := 4) (m := 1) (by decide) (by decide) (fun _ => 2) (by norm_num)]
  norm_num

-- The field changes the energy by precisely one field unit per active site.
example (J M h : ℝ) : meanFieldHamiltonian 1 (fun _ : Fin 4 => 2) J M h (fun _ => true) =
    J * M ^ 2 * 4 - 4 * (h + J * M * 2) := by
  rw [meanFieldHamiltonian_eq (N := 4) (m := 1) (by decide) (by decide) (fun _ => 2) (by norm_num)]
  simp [mul_add]

-- The fixed point is half activity for uncoupled, unbiased spins at any positive temperature.
example {β : ℝ} (hβ : 0 < β) :
    (1 / 2 : ℝ) = meanActiveFraction 1 (fun _ : Fin 4 => 2) β 0 (1 / 2) 0 := by
  apply (meanFieldEquation (N := 4) (m := 1) (by decide) (by decide) (fun _ => 2)
    (by norm_num) hβ 0 (1 / 2) 0).2
  norm_num

-- At trial activity one the negative coupling produces opposite local fields at degrees one
-- and three. Their activation probabilities add to one, even away from a fixed point.
example : meanActiveFraction 1 (![1, 2, 2, 3] : Fin 4 → ℕ) 1 (-1) 1 2 = 1 / 2 := by
  rw [meanActiveFraction_eq (N := 4) (m := 1) (by decide) (by decide) ![1, 2, 2, 3]
    (by norm_num [Fin.sum_univ_four]) (by norm_num : (0 : ℝ) < 1)]
  norm_num [Fin.sum_univ_four, sigmoid_neg]
  ring
