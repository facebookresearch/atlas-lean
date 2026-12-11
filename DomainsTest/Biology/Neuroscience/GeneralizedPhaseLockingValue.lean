/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.GeneralizedPhaseLockingValue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for generalized phase locking -/

open SpikeFieldCoupling

-- Opposite phases for two spikes of *one* unit cancel in the complex mean.
example : phaseLockingCoefficient ![0, Real.pi] = 0 := by
  simp [phaseLockingCoefficient, Fin.sum_univ_two, mul_comm Complex.I, Complex.exp_pi_mul_I]

-- Opposite locking phases of *different* units do not cancel in a single-channel gPLV.
example : generalizedPLV !![1, -1] = Real.sqrt 2 := by
  rw [generalizedPLV_singleChannel]
  norm_num [Fin.sum_univ_two]

-- The source's two spike-count normalizations differ even with four identical unit samples.
example : analyticCouplingMatrix (S := fun _ : Fin 1 ↦ Fin 4)
      (fun (_ : Fin 1) _ _ ↦ 1) 0 0 = 2 ∧
    phaseCouplingMatrix (S := fun _ : Fin 1 ↦ Fin 4)
      (fun (_ : Fin 1) _ _ ↦ 0) 0 0 = 1 := by
  norm_num [analyticCouplingMatrix, phaseCouplingMatrix, phaseLockingCoefficient]

-- Two trials with one and zero spikes respectively: the silent trial is not given equal weight.
example : phaseLockingCoefficient (S := (k : Fin 2) × Fin (![1, 0] k)) (fun _ ↦ 0) = 1 := by
  norm_num [phaseLockingCoefficient, Fintype.card_sigma, Fin.sum_univ_two]

-- A silent unit contributes a zero column, not a unit phase.
example : phaseLockingCoefficient (S := Fin 0) (fun _ ↦ 0) = 0 := by
  simp [phaseLockingCoefficient]

-- With four effective channels and nine units the raw detection threshold is five.
example : Real.sqrt ((9 : ℝ) * detectionEdge 4 9) = 5 := by
  rw [detectionEdge, Real.sqrt_div (by norm_num : 0 ≤ (4 : ℝ))]
  norm_num
