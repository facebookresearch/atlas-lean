/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.SynapticBalancing
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Fixed-gain transport and boundary cases for synaptic costs -/

open Domains.Biology.Neuroscience.SynapticBalancing Matrix Set

namespace DomainsTest.Biology.Neuroscience.SynapticBalancing

private noncomputable def unitTime : {r : ℝ // 0 < r} := ⟨1, zero_lt_one⟩

private def relay : Weights 1 1 1 := ⟨1, 1, fun _ _ ↦ 3⟩
private def ramp (t : ℝ) : Fin 1 → ℝ := fun _ ↦ t
private def relu (z : ℝ) : ℝ := max z 0

private theorem relu_homogeneous (a : ℝ) (ha : 0 < a) (z : ℝ) : relu (a * z) = a * relu z := by
  rcases le_total 0 z with hz | hz
  · simp [relu, hz, mul_nonneg ha.le hz]
  · simp [relu, hz, mul_nonpos_of_nonneg_of_nonpos ha.le hz]

-- The nonzero recurrent weight cancels the leak on this trajectory, including the ReLU kink.
private theorem ramp_solves : relay.IsSolution relu unitTime unitTime (fun _ _ ↦ 1) ramp := by
  refine ⟨rfl, fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  have field_at : (unitTime.val⁻¹ • relay.field relu (ramp t) (fun _ ↦ 1)) i = 1 := by
    simp [relay, Weights.field, ramp, relu, unitTime, ht.1]
  rw [field_at]
  exact (hasDerivAt_id t).hasDerivWithinAt

private theorem ramp_readout (h : Fin 1 → ℝ) :
    (relay.rescale h).output *ᵥ
      (solutionEquiv relay h relu_homogeneous unitTime unitTime _ ⟨ramp, ramp_solves⟩).val 1 =
      fun _ ↦ (3 : ℝ) := by
  rw [solutionEquiv_readout]
  funext i
  change (∑ j : Fin 1, (3 : ℝ) * ramp 1 j) = 3
  simp [ramp]

-- Negative recurrent weights still contribute positive power-law costs. The diagonal is zero.
private def pair : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; 3, 0]
private def coeff : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1

private theorem pair_imbalance : imbalance pair coeff 2 0 0 = -5 ∧
    imbalance pair coeff 2 0 1 = 5 := by
  norm_num [imbalance, edgeCost_eq, Fin.sum_univ_two, pair, coeff]

private theorem pair_dissipation {h : ℝ → Fin 2 → ℝ} (h0 : h 0 = 0)
    (hd : HasDerivAt h (imbalance pair coeff 2 0) 0) :
    HasDerivAt (fun r ↦ totalCost pair coeff 2 (h r)) (-100) 0 := by
  rw [← h0] at hd
  have d := (balancing_dissipation pair coeff 2 (s := univ) hd.hasDerivWithinAt).hasDerivAt
  norm_num [h0, Fin.sum_univ_two, pair_imbalance.1, pair_imbalance.2] at d
  exact d

-- A single directed edge rules out existence of a finite minimizer, even with positive exponent.
private def oneWay : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, 0]

private theorem oneWay_no_minimum (x : Fin 2 → ℝ) :
    ¬ ∀ y, totalCost oneWay coeff 1 x ≤ totalCost oneWay coeff 1 y := by
  intro hm
  have hz := (balanced_iff_minimizes oneWay coeff 1 (fun _ _ ↦ zero_le_one) zero_lt_one x).2 hm 0
  simp [imbalance, Fin.sum_univ_two, edgeCost_eq, oneWay, coeff] at hz

-- With unit coefficient in each direction, opposite signs but equal magnitudes balance.
private theorem twoWay_minimum (y : Fin 2 → ℝ) :
    totalCost (!![0, -1; 1, 0]) coeff 2 0 ≤ totalCost (!![0, -1; 1, 0]) coeff 2 y := by
  apply (balanced_iff_minimizes _ coeff 2 (fun _ _ ↦ zero_le_one) (by norm_num) 0).1 _ y
  intro i
  fin_cases i <;> norm_num [imbalance, edgeCost_eq, Fin.sum_univ_two, coeff]

private theorem empty_cost (x : Fin 0 → ℝ) (J α : Matrix (Fin 0) (Fin 0) ℝ) (p : ℝ) :
    totalCost J α p x = 0 := by simp [totalCost]

end DomainsTest.Biology.Neuroscience.SynapticBalancing
