/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Residual estimates for clipped finite kernels

A clipped affine kernel contracts differences in a weighted pointwise bound
if the kernel sends the weight below a strict multiple of itself. For two
approximate fixed states whose difference has some finite weighted bound,
their separate residual bounds give a sharper bound on their difference.
The weight can vanish or be unbounded, and no division by it is needed.
-/

public section

open Filter Topology BigOperators

variable {ι : Type*}

/-- Add the bias to the weighted row and clip the result above by `cap`. -/
noncomputable def clippedAffineKernel (s : ι → Finset ι) (w : ι → ι → ℝ)
    (cap bias u : ι → ℝ) (i : ι) : ℝ :=
  min (cap i) (bias i + ∑ j ∈ s i, w i j * u j)

/-- The clipped affine update at one coordinate. -/
theorem clippedAffineKernel_apply (s : ι → Finset ι) (w : ι → ι → ℝ)
    (cap bias u : ι → ℝ) (i : ι) : clippedAffineKernel s w cap bias u i =
      min (cap i) (bias i + ∑ j ∈ s i, w i j * u j) := by
  unfold clippedAffineKernel
  rfl

private theorem min_sub_min_le_abs (c a b : ℝ) : min c a - min c b ≤ |a - b| := by
  by_cases h : c ≤ b
  · rw [min_eq_left h]
    have hc := min_le_left c a
    have h0 := abs_nonneg (a - b)
    linarith only [hc, h0]
  · rw [min_eq_right (le_of_not_ge h)]
    have ha := min_le_right c a
    have hab := le_abs_self (a - b)
    linarith only [ha, hab]

private theorem abs_clipped_difference_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  apply abs_le.mpr
  refine ⟨?_, min_sub_min_le_abs c a b⟩
  have h := min_sub_min_le_abs c b a
  rw [abs_sub_comm b a] at h
  linarith only [h]

/-- Clipping cannot increase the difference between two row outputs. -/
theorem abs_sub_clippedAffineKernel_le (s : ι → Finset ι) (w : ι → ι → ℝ)
    (cap bias u v : ι → ℝ) (hw : ∀ i j, j ∈ s i → 0 ≤ w i j) (i : ι) :
    |clippedAffineKernel s w cap bias u i - clippedAffineKernel s w cap bias v i| ≤
      ∑ j ∈ s i, w i j * |u j - v j| := by
  have difference :
      (bias i + ∑ j ∈ s i, w i j * u j) - (bias i + ∑ j ∈ s i, w i j * v j) =
        ∑ j ∈ s i, w i j * (u j - v j) := by
    calc
      _ = (∑ j ∈ s i, w i j * u j) - (∑ j ∈ s i, w i j * v j) := by ring
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib]
  rw [clippedAffineKernel_apply, clippedAffineKernel_apply]
  refine (abs_clipped_difference_le _ _ _).trans ?_
  rw [difference]
  calc
    _ ≤ ∑ j ∈ s i, |w i j * (u j - v j)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_congr rfl fun j hj ↦ by rw [abs_mul, abs_of_nonneg (hw i j hj)]

/-- Separate residual bounds control the separation of two approximate fixed states
in a weighted pointwise bound, provided there is some finite initial separation bound. -/
theorem abs_sub_le_of_clipped_kernel_residuals (s : ι → Finset ι) (w : ι → ι → ℝ)
    (cap bias p u v : ι → ℝ) (hw : ∀ i j, j ∈ s i → 0 ≤ w i j) (hp : ∀ i, 0 ≤ p i)
    {ρ ε δ K : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (contract : ∀ i, (∑ j ∈ s i, w i j * p j) ≤ ρ * p i)
    (separation : ∀ i, |u i - v i| ≤ K * p i)
    (resU : ∀ i, |u i - clippedAffineKernel s w cap bias u i| ≤ ε * p i)
    (resV : ∀ i, |v i - clippedAffineKernel s w cap bias v i| ≤ δ * p i) (i : ι) :
    |u i - v i| ≤ ((ε + δ) / (1 - ρ)) * p i := by
  let T := clippedAffineKernel s w cap bias
  let L := (ε + δ) / (1 - ρ)
  have den : 0 < 1 - ρ := sub_pos.mpr hρ1
  have L0 : 0 ≤ L := div_nonneg (add_nonneg hε hδ) den.le
  have balance : ρ * L + (ε + δ) = L := by
    have h : L * (1 - ρ) = ε + δ := div_mul_cancel₀ _ den.ne'
    linarith only [h]
  have improve (C : ℝ) (hC : 0 ≤ C) (bound : ∀ j, |u j - v j| ≤ C * p j) (j : ι) :
      |u j - v j| ≤ (ρ * C + (ε + δ)) * p j := by
    have row : |T u j - T v j| ≤ (ρ * C) * p j := calc
      _ ≤ ∑ a ∈ s j, w j a * |u a - v a| :=
        abs_sub_clippedAffineKernel_le s w cap bias u v hw j
      _ ≤ ∑ a ∈ s j, w j a * (p a * C) := Finset.sum_le_sum fun a ha ↦
        mul_le_mul_of_nonneg_left (by simpa only [mul_comm (p a) C] using bound a) (hw j a ha)
      _ = (∑ a ∈ s j, w j a * p a) * C := by simp only [mul_assoc, Finset.sum_mul]
      _ ≤ (ρ * p j) * C := mul_le_mul_of_nonneg_right (contract j) hC
      _ = _ := by ring
    have first := abs_sub_le (u j) (T u j) (v j)
    have second := abs_sub_le (T u j) (T v j) (v j)
    have last : |T v j - v j| ≤ δ * p j := (abs_sub_comm _ _).le.trans (resV j)
    have start : |u j - T u j| ≤ ε * p j := resU j
    linarith only [first, second, row, last, start]
  have iterBound (n : ℕ) (j : ι) : |u j - v j| ≤ (ρ ^ n * K + L) * p j := by
    induction n generalizing j with
    | zero =>
      simpa only [pow_zero, one_mul] using (separation j).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right L0) (hp j))
    | succ n ih =>
      have nonnegative : 0 ≤ ρ ^ n * K + L := add_nonneg (mul_nonneg (pow_nonneg hρ0 n) hK) L0
      have h := improve _ nonnegative ih j
      have identity : ρ * (ρ ^ n * K + L) + (ε + δ) = ρ ^ (n + 1) * K + L := by
        calc
          _ = ρ ^ (n + 1) * K + (ρ * L + (ε + δ)) := by rw [pow_succ]; ring
          _ = _ := by rw [balance]
      rwa [identity] at h
  have power := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have limit : Tendsto (fun n ↦ (ρ ^ n * K + L) * p i) atTop (𝓝 (L * p i)) := by
    simpa only [zero_mul, zero_add] using (((power.mul_const K).add_const L).mul_const (p i))
  exact ge_of_tendsto limit (Eventually.of_forall (fun n ↦ iterBound n i))

/-- Fixed states at finite weighted separation must coincide. -/
theorem eq_of_clippedAffineKernel_fixed (s : ι → Finset ι) (w : ι → ι → ℝ)
    (cap bias p u v : ι → ℝ) (hw : ∀ i j, j ∈ s i → 0 ≤ w i j) (hp : ∀ i, 0 ≤ p i)
    {ρ K : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hK : 0 ≤ K)
    (contract : ∀ i, (∑ j ∈ s i, w i j * p j) ≤ ρ * p i)
    (separation : ∀ i, |u i - v i| ≤ K * p i)
    (fixedU : clippedAffineKernel s w cap bias u = u)
    (fixedV : clippedAffineKernel s w cap bias v = v) : u = v := by
  funext i
  have h := abs_sub_le_of_clipped_kernel_residuals s w cap bias p u v hw hp hρ0 hρ1
    (ε := 0) (δ := 0) le_rfl le_rfl hK contract separation
    (fun j ↦ by simp [fixedU]) (fun j ↦ by simp [fixedV]) i
  have zero : |u i - v i| ≤ 0 := by simpa only [add_zero, zero_div, zero_mul] using h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm zero (abs_nonneg _)))
