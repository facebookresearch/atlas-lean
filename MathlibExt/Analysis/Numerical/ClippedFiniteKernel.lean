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
# An exact decay criterion for clipped finite kernels

A recurrence may read several coordinates through a nonnegative weighted sum.
If every trajectory under consideration has a prescribed state envelope, the
homogeneous recurrence started at that envelope and clipped at every step tests
whether all these trajectories decay under pointwise vanishing errors. Each row
has a finite dependency set, but the index type need not be finite and the row
sums need not be bounded by a common constant.
-/

public section

open Filter Topology BigOperators

variable {ι : Type*}

/-- The homogeneous trajectory started at `B` and clipped to `B` after every step. -/
noncomputable def clippedKernelEnvelope (s : ι → Finset ι) (w : ι → ι → ℝ)
    (B : ι → ℝ) : ℕ → ι → ℝ
  | 0, i => B i
  | d + 1, i => min (B i) (∑ j ∈ s i, w i j * clippedKernelEnvelope s w B d j)

@[simp] theorem clippedKernelEnvelope_zero (s : ι → Finset ι) (w : ι → ι → ℝ)
    (B : ι → ℝ) (i : ι) : clippedKernelEnvelope s w B 0 i = B i := by
  simp only [clippedKernelEnvelope]

@[simp] theorem clippedKernelEnvelope_succ (s : ι → Finset ι) (w : ι → ι → ℝ)
    (B : ι → ℝ) (d : ℕ) (i : ι) : clippedKernelEnvelope s w B (d + 1) i =
      min (B i) (∑ j ∈ s i, w i j * clippedKernelEnvelope s w B d j) := by
  simp only [clippedKernelEnvelope]

/-- All clipped iterates are nonnegative and bounded by the envelope. -/
theorem clippedKernelEnvelope_bounds (s : ι → Finset ι) (w : ι → ι → ℝ) (B : ι → ℝ)
    (hw : ∀ i j, j ∈ s i → 0 ≤ w i j) (hB : ∀ i, 0 ≤ B i) (d : ℕ) (i : ι) :
    0 ≤ clippedKernelEnvelope s w B d i ∧ clippedKernelEnvelope s w B d i ≤ B i := by
  induction d generalizing i with
  | zero => rw [clippedKernelEnvelope_zero]; exact ⟨hB i, le_rfl⟩
  | succ d ih =>
    rw [clippedKernelEnvelope_succ]
    exact ⟨le_min (hB i) (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw i j hj) (ih j).1),
      min_le_left _ _⟩

/-- At each fixed depth, the clipped iterate bounds the late trajectory up to any
positive tolerance. The cutoffs are combined only across the current finite row. -/
theorem eventually_abs_le_clippedKernelEnvelope_add (s : ι → Finset ι) (w : ι → ι → ℝ)
    (B : ι → ℝ) (x e : ℕ → ι → ℝ) (hw : ∀ i j, j ∈ s i → 0 ≤ w i j)
    (bounded : ∀ k i, |x k i| ≤ B i)
    (step : ∀ k i, |x (k + 1) i| ≤ (∑ j ∈ s i, w i j * |x k j|) + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0))
    (d : ℕ) (i : ι) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, |x k i| ≤ clippedKernelEnvelope s w B d i + ε := by
  induction d generalizing i ε with
  | zero =>
    apply eventually_atTop.mpr
    exact ⟨0, fun k _ ↦ by
      rw [clippedKernelEnvelope_zero]
      exact (bounded k i).trans (le_add_of_nonneg_right hε.le)⟩
  | succ d ih =>
    let m := ∑ j ∈ s i, w i j
    have m0 : 0 ≤ m := Finset.sum_nonneg (hw i)
    have den : 0 < m + 1 := add_pos_of_nonneg_of_pos m0 zero_lt_one
    let η := ε / 2 / (m + 1)
    have hη : 0 < η := div_pos (half_pos hε) den
    have cost : m * η ≤ ε / 2 := calc
      _ ≤ (m + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = _ := by rw [mul_comm]; exact div_mul_cancel₀ _ den.ne'
    have localBounds : ∀ᶠ k in atTop, ∀ j ∈ s i,
        |x k j| ≤ clippedKernelEnvelope s w B d j + η :=
      (eventually_all_finset (s i)).mpr (fun j _ ↦ ih j η hη)
    obtain ⟨N, hN⟩ := eventually_atTop.mp localBounds
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (vanish i) (ε / 2) (half_pos hε)
    apply eventually_atTop.mpr
    refine ⟨max N L + 1, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hn : max N L ≤ n := Nat.le_of_succ_le_succ hk
    have small := hL n ((le_max_right N L).trans hn)
    rw [Real.dist_eq, sub_zero] at small
    have rowBound : (∑ j ∈ s i, w i j * |x n j|) ≤
        (∑ j ∈ s i, w i j * clippedKernelEnvelope s w B d j) + m * η := calc
      _ ≤ ∑ j ∈ s i, w i j * (clippedKernelEnvelope s w B d j + η) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hN n ((le_max_left N L).trans hn) j hj) (hw i j hj)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, m]
    have advance := step n i
    rw [clippedKernelEnvelope_succ]
    rcases le_total (B i) (∑ j ∈ s i, w i j * clippedKernelEnvelope s w B d j) with h | h
    · rw [min_eq_left h]
      exact (bounded (n + 1) i).trans (le_add_of_nonneg_right hε.le)
    · rw [min_eq_right h]
      linarith only [advance, rowBound, small, cost]

/-- At a coordinate `i`, the clipped homogeneous trajectory tends to zero if and only
if all envelope-bounded trajectories with pointwise vanishing errors tend to zero there. -/
theorem clipped_finite_kernel_decay_iff (s : ι → Finset ι) (w : ι → ι → ℝ) (B : ι → ℝ)
    (hw : ∀ i j, j ∈ s i → 0 ≤ w i j) (hB : ∀ i, 0 ≤ B i) (i : ι) :
    Tendsto (fun d ↦ clippedKernelEnvelope s w B d i) atTop (𝓝 0) ↔
      ∀ (x e : ℕ → ι → ℝ), (∀ k j, |x k j| ≤ B j) →
        (∀ k j, |x (k + 1) j| ≤ (∑ a ∈ s j, w j a * |x k a|) + |e k j|) →
        (∀ j, Tendsto (fun k ↦ e k j) atTop (𝓝 0)) →
        Tendsto (fun k ↦ x k i) atTop (𝓝 0) := by
  constructor
  · intro decay x e bounded step vanish
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp decay (ε / 2) (half_pos hε)
    have near := hd d le_rfl
    rw [Real.dist_eq, sub_zero] at near
    have first := (le_abs_self _).trans_lt near
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_abs_le_clippedKernelEnvelope_add
      s w B x e hw bounded step vanish d i (ε / 2) (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    have h := hN k hk
    rw [Real.dist_eq, sub_zero]
    linarith only [h, first]
  · intro decay
    refine decay (clippedKernelEnvelope s w B) (fun _ _ ↦ 0) ?_ ?_ (fun _ ↦ tendsto_const_nhds)
    · intro k j
      have h := clippedKernelEnvelope_bounds s w B hw hB k j
      simpa only [abs_of_nonneg h.1] using h.2
    · intro k j
      have nonnegative (a : ι) : 0 ≤ clippedKernelEnvelope s w B k a :=
        (clippedKernelEnvelope_bounds s w B hw hB k a).1
      rw [abs_of_nonneg (clippedKernelEnvelope_bounds s w B hw hB (k + 1) j).1,
        abs_zero, add_zero, clippedKernelEnvelope_succ]
      simpa only [abs_of_nonneg (nonnegative _)] using
        (min_le_right (B j) (∑ a ∈ s j, w j a * clippedKernelEnvelope s w B k a))
