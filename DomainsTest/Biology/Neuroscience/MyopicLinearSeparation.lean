/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.MyopicLinearSeparation
import Mathlib.Tactic.NormNum

/-! # Tests for one-step myopic control -/

@[expose] public section

open Matrix MeasureTheory MyopicControl

namespace MyopicControlTest

-- With unit gain, mismatch, penalty and mean, the optimizer is −1/2, not −1.
example : linearFeedback (n := 1) (m := 1) 1 0 1 1 (fun _ ↦ 1) 0 = -1 / 2 := by
  norm_num [linearFeedback, Matrix.inv_subsingleton, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fin.sum_univ_one, Ring.inverse_eq_inv, Matrix.ofNat_apply]

-- The actual one-step cost at the optimum, including the nonzero squared mean mismatch.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    cost (n := 1) (m := 1) P (fun _ u _ ↦ 1 + u 0) (fun _ _ ↦ 0) 1 (fun _ ↦ -1 / 2) =
      1 / 2 := by
  norm_num [cost, dotProduct, Fin.sum_univ_one]

-- Same mean, possibly different covariance and even different sample spaces.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {n m : ℕ} {X : Ω → Fin n → ℝ}
    {Y : Ω' → Fin n → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 Q)
    (hmean : CDIS.meanVector (fun i ω ↦ X ω i) P = CDIS.meanVector (fun i ω ↦ Y ω i) Q)
    (A T : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (u : Fin m → ℝ) :
    IsMinOn (cost P (fun ω v ↦ A *ᵥ X ω + B *ᵥ v) (fun ω ↦ T *ᵥ X ω) γ) Set.univ u ↔
      IsMinOn (cost Q (fun ω v ↦ A *ᵥ Y ω + B *ᵥ v) (fun ω ↦ T *ᵥ Y ω) γ) Set.univ u := by
  rw [isMinOn_linear_cost_iff hX A T B hγ, isMinOn_linear_cost_iff hY A T B hγ, hmean]

-- With no actuation the linearized formula vanishes for arbitrary increments.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n m : ℕ} (f G : Ω → Fin n → ℝ) (γ : ℝ) :
    linearizedFeedback (m := m) P f G (fun _ ↦ 0) γ = 0 := by
  simp [linearizedFeedback]
  exact Matrix.mulVec_zero _

end MyopicControlTest
