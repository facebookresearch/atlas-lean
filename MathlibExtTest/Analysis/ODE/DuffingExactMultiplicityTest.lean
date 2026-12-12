/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.DuffingExactMultiplicity
import Mathlib.Analysis.Real.Pi.Bounds

/-! Client checks for the strict forcing regimes and the threshold of the cubic Duffing equation. -/

open Filter ODE Set
open scoped Topology

private theorem frequency_bound : (1 : ℝ) < (Real.pi / 1) ^ 2 + 1 ^ 2 / 4 := by
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

-- Above the threshold, there is a unique negative unstable periodic solution.
private theorem above_threshold : ∃! x : ℝ → ℝ,
    DuffingPeriodicSolution 1 1 1 (fun _ ↦ 1) x ∧
      (∀ t, x t < 0) ∧ ¬ DuffingLyapunovStable 1 1 (fun _ ↦ 1) x := by
  have hlarge : Real.sqrt (4 * (1 : ℝ) ^ 3 / 27) < 1 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨x, hx, huniq, hneg, hunstable⟩ :=
    (duffing_exact_multiplicity 1 1 1 (fun _ ↦ 1)
      (by norm_num) (by norm_num) (by norm_num) continuous_const (fun _ ↦ rfl)
      (fun _ ↦ by norm_num) frequency_bound).1 (fun _ ↦ hlarge)
  exact ⟨x, ⟨hx, hneg, hunstable⟩, fun y hy ↦ huniq y hy.1⟩

-- The stable middle solution supplies an integral curve and attracts nearby initial states.
private theorem below_threshold : ∃ x₁ x₂ x₃ : ℝ → ℝ,
    (∀ t, x₁ t < 0 ∧ 0 < x₂ t ∧ x₂ t < x₃ t) ∧
    (∀ y : ℝ → ℝ, DuffingPeriodicSolution 1 1 1 (fun _ ↦ 1 / 10) y →
      y = x₁ ∨ y = x₂ ∨ y = x₃) ∧
    Function.Periodic x₂ 1 ∧ ContDiff ℝ 2 x₂ ∧
    IsIntegralCurve (fun t ↦ (x₂ t, deriv x₂ t)) (duffingField 1 1 (fun _ ↦ 1 / 10)) ∧
    ∃ δ > (0 : ℝ), ∀ z : ℝ × ℝ, dist z (x₂ 0, deriv x₂ 0) < δ →
      (∃ y : ℝ → ℝ × ℝ, y 0 = z ∧
        IsIntegralCurveOn y (duffingField 1 1 (fun _ ↦ 1 / 10)) (Ici 0)) ∧
      ∀ y : ℝ → ℝ × ℝ, y 0 = z →
        IsIntegralCurveOn y (duffingField 1 1 (fun _ ↦ 1 / 10)) (Ici 0) →
        Tendsto (fun t ↦ y t - (x₂ t, deriv x₂ t)) atTop (𝓝 0) := by
  have hsmall : (1 : ℝ) / 10 < Real.sqrt (4 * (1 : ℝ) ^ 3 / 27) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  obtain ⟨x₁, x₂, x₃, _, hx₂, _, huniq, hord, hsign, hstable, _, _⟩ :=
    (duffing_exact_multiplicity 1 1 1 (fun _ ↦ 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) continuous_const (fun _ ↦ rfl)
      (fun _ ↦ by norm_num) frequency_bound).2 (fun _ ↦ ⟨by norm_num, hsmall⟩)
  exact ⟨x₁, x₂, x₃, fun t ↦ ⟨(hsign t).1, (hsign t).2.1, (hord t).2⟩,
    huniq, hx₂.periodic, hx₂.contDiff, hx₂.isIntegralCurve, hstable.exists_forall_tendsto⟩

-- Stability gives a uniform radius for every positive finite time horizon.
private theorem finite_time_control {a c : ℝ} {h x : ℝ → ℝ}
    (hx : DuffingAsymptoticallyStable a c h x) :
    ∃ δ > (0 : ℝ), ∀ b > (0 : ℝ), ∀ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (duffingField a c h) (Icc 0 b) →
      dist (y 0) (x 0, deriv x 0) < δ → dist (y b) (x b, deriv x b) < 1 := by
  obtain ⟨δ, hδ, hclose⟩ := hx.lyapunovStable.exists_forall_dist_lt (show (0 : ℝ) < 1 by norm_num)
  exact ⟨δ, hδ, fun b hb y hy hy0 ↦ hclose b hb y hy hy0 b ⟨hb.le, le_rfl⟩⟩

-- At the threshold for a = 3 there are at least two distinct constant solutions.
private theorem threshold :
    Real.sqrt (4 * (3 : ℝ) ^ 3 / 27) = 2 ∧
    DuffingPeriodicSolution 3 1 1 (fun _ ↦ 2) (fun _ ↦ 1) ∧
    DuffingPeriodicSolution 3 1 1 (fun _ ↦ 2) (fun _ ↦ -2) ∧
    (fun _ : ℝ ↦ (1 : ℝ)) ≠ (fun _ ↦ -2) := by
  refine ⟨(Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num), ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ rfl, contDiff_const, fun _ ↦ by norm_num [deriv_const]⟩
  · exact ⟨fun _ ↦ rfl, contDiff_const, fun _ ↦ by norm_num [deriv_const]⟩
  · intro heq
    have hzero := congrFun heq 0
    norm_num at hzero

-- A zero trajectory cannot solve the equation with nonzero constant forcing.
private theorem zero_not_solution : ¬ DuffingPeriodicSolution 3 1 1 (fun _ ↦ 2) (fun _ ↦ 0) := by
  intro hzero
  have heq := hzero.eq_forcing 0
  norm_num [deriv_const] at heq

-- For `a = 2`, `c = 3` and constant forcing `5`, the field sends `(2, 1)` to `(1, 6)`.
private theorem duffingField_two_one :
    duffingField 2 3 (fun _ ↦ 5) 0 (2, 1) = (1, 6) := by
  norm_num [duffingField]
