/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.InexactWeightedPicard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

private def weight (i : ℕ) : ℝ := i
private noncomputable def halfStep (u : ℕ → ℝ) (i : ℕ) : ℝ := u i / 2
private theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := Nat.cast_nonneg i

private theorem half_contract : ContractsCoordinateBounds halfStep weight (1 / 2) := by
  apply ContractsCoordinateBounds.of_bound
  intro u v C _ bound i
  have idn : halfStep u i - halfStep v i = (1 / 2 : ℝ) * (u i - v i) := by
    unfold halfStep
    ring
  rw [Real.dist_eq, idn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using bound i) (by norm_num)

private theorem fixed_zero : halfStep (fun _ ↦ 0) = (fun _ ↦ 0) := by
  funext i
  simp [halfStep]

private theorem persistent_error (i : ℕ) : dist (weight i) (halfStep weight i) = (1 / 2) * weight i := by
  rw [Real.dist_eq]
  have h : weight i - halfStep weight i = (1 / 2 : ℝ) * weight i := by
    unfold halfStep
    ring
  rw [h, abs_of_nonneg (mul_nonneg (by norm_num) (weight_nonneg i))]

-- The persistent error grows without an unweighted bound, while the weight vanishes at zero.
example (M : ℝ) : ∃ i : ℕ, M < dist (weight i) (halfStep weight i) := by
  obtain ⟨i, hi⟩ := exists_nat_gt (2 * M)
  refine ⟨i, ?_⟩
  rw [persistent_error, weight]
  linarith

-- The stationary inexact trajectory attains the weighted radius at coordinate one.
example (θ : ℝ) (hθ : 0 < θ) :
    (∀ᶠ _n : ℕ in atTop, ∀ i, dist (weight i) (0 : ℝ) ≤ (1 + θ) * weight i) ∧
      dist (weight 1) (0 : ℝ) = 1 := by
  constructor
  · have h := eventually_dist_le_of_inexact_weighted_picard (X := fun _ : ℕ ↦ ℝ)
      halfStep weight (fun _ ↦ 0) (fun _ ↦ weight) (fun _ ↦ 1 / 2)
      (K := 1) (η := 1 / 2) (by norm_num) (by norm_num) weight_nonneg (by norm_num)
      (fun _ ↦ by norm_num) (by norm_num) hθ half_contract fixed_zero
      (fun i ↦ by rw [Real.dist_eq, sub_zero, abs_of_nonneg (weight_nonneg i), one_mul])
      (fun _ i ↦ (persistent_error i).le) (Eventually.of_forall fun _ ↦ le_rfl)
    norm_num at h
    exact eventually_atTop.mpr h
  · norm_num [weight, Real.dist_eq]

-- With vanishing relative errors, convergence holds without a uniform absolute error bound.
example (x : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (initial : ∀ i, dist (x 0 i) (0 : ℝ) ≤ weight i)
    (error : ∀ n i, dist (x (n + 1) i) (halfStep (x n) i) ≤ e n * weight i)
    (vanish : Tendsto e atTop (𝓝 0)) (i : ℕ) : Tendsto (fun n ↦ x n i) atTop (𝓝 0) :=
  tendsto_of_inexact_weighted_picard (X := fun _ : ℕ ↦ ℝ) halfStep weight (fun _ ↦ 0) x e
    (K := 1) (by norm_num) (by norm_num) weight_nonneg (by norm_num) he half_contract fixed_zero
    (fun j ↦ by simpa only [one_mul] using initial j) error vanish i
