/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# A decay criterion for clipped dependency orbits

For a scalar recurrence along a fixed successor map, the state envelope bounds
every intermediate value, not just the value at the start of a time window.
Clipping the homogeneous recurrence at each coordinate gives an exact criterion
for forcing all envelope-bounded trajectories with pointwise vanishing errors
to decay at a given coordinate.
-/

public section

open Filter Topology

variable {ι : Type*}

/-- Start at the state envelope and apply the homogeneous step, clipping each
new value at the envelope of its output coordinate. -/
noncomputable def clippedOrbitEnvelope (f : ι → ι) (q B : ι → ℝ) : ℕ → ι → ℝ
  | 0, i => B i
  | d + 1, i => min (B i) (q i * clippedOrbitEnvelope f q B d (f i))

@[simp] theorem clippedOrbitEnvelope_zero (f : ι → ι) (q B : ι → ℝ) (i : ι) :
    clippedOrbitEnvelope f q B 0 i = B i := by
  simp only [clippedOrbitEnvelope]

@[simp] theorem clippedOrbitEnvelope_succ (f : ι → ι) (q B : ι → ℝ) (d : ℕ) (i : ι) :
    clippedOrbitEnvelope f q B (d + 1) i =
      min (B i) (q i * clippedOrbitEnvelope f q B d (f i)) := by
  simp only [clippedOrbitEnvelope]

/-- Clipping preserves nonnegativity and bounds every iterate by the original envelope. -/
theorem clippedOrbitEnvelope_bounds (f : ι → ι) (q B : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hB : ∀ i, 0 ≤ B i) (d : ℕ) (i : ι) :
    0 ≤ clippedOrbitEnvelope f q B d i ∧ clippedOrbitEnvelope f q B d i ≤ B i := by
  induction d generalizing i with
  | zero => simpa only [clippedOrbitEnvelope_zero, le_refl, and_true] using hB i
  | succ d ih =>
    rw [clippedOrbitEnvelope_succ]
    exact ⟨le_min (hB i) (mul_nonneg (hq i) (ih (f i)).1), min_le_left _ _⟩

/-- For each fixed depth, the clipped homogeneous iterate bounds the late state up to
any positive tolerance when the errors vanish pointwise. -/
theorem eventually_abs_le_clippedOrbitEnvelope_add (f : ι → ι) (q B : ι → ℝ)
    (x e : ℕ → ι → ℝ) (hq : ∀ i, 0 ≤ q i) (bounded : ∀ k i, |x k i| ≤ B i)
    (step : ∀ k i, |x (k + 1) i| ≤ q i * |x k (f i)| + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0))
    (d : ℕ) (i : ι) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, |x k i| ≤ clippedOrbitEnvelope f q B d i + ε := by
  induction d generalizing i ε with
  | zero =>
    apply eventually_atTop.mpr
    exact ⟨0, fun k _ ↦ by
      rw [clippedOrbitEnvelope_zero]
      exact (bounded k i).trans (le_add_of_nonneg_right hε.le)⟩
  | succ d ih =>
    have den : 0 < q i + 1 := add_pos_of_nonneg_of_pos (hq i) zero_lt_one
    let η := ε / 2 / (q i + 1)
    have hη : 0 < η := div_pos (half_pos hε) den
    have scaled : q i * η ≤ ε / 2 := calc
      q i * η ≤ (q i + 1) * η :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ den.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ih (f i) η hη)
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (vanish i) (ε / 2) (half_pos hε)
    apply eventually_atTop.mpr
    refine ⟨max N L + 1, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj : max N L ≤ j := Nat.le_of_succ_le_succ hk
    have small := hL j ((le_max_right N L).trans hj)
    rw [Real.dist_eq, sub_zero] at small
    have prev := mul_le_mul_of_nonneg_left (hN j ((le_max_left N L).trans hj)) (hq i)
    rw [mul_add] at prev
    have advance := step j i
    rw [clippedOrbitEnvelope_succ]
    rcases le_total (B i) (q i * clippedOrbitEnvelope f q B d (f i)) with h | h
    · rw [min_eq_left h]
      exact (bounded (j + 1) i).trans (le_add_of_nonneg_right hε.le)
    · rw [min_eq_right h]
      linarith only [advance, prev, small, scaled]

/-- The clipped homogeneous orbit tends to zero at `i` exactly when every admissible
trajectory with pointwise vanishing errors tends to zero there. The reverse implication
uses the clipped orbit itself with zero errors. -/
theorem clipped_orbit_decay_iff (f : ι → ι) (q B : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hB : ∀ i, 0 ≤ B i) (i : ι) :
    Tendsto (fun d ↦ clippedOrbitEnvelope f q B d i) atTop (𝓝 0) ↔
      ∀ (x e : ℕ → ι → ℝ), (∀ k j, |x k j| ≤ B j) →
        (∀ k j, |x (k + 1) j| ≤ q j * |x k (f j)| + |e k j|) →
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
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_abs_le_clippedOrbitEnvelope_add
      f q B x e hq bounded step vanish d i (ε / 2) (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    have h := hN k hk
    rw [Real.dist_eq, sub_zero]
    linarith only [h, first]
  · intro decay
    refine decay (clippedOrbitEnvelope f q B) (fun _ _ ↦ 0) ?_ ?_ (fun _ ↦ tendsto_const_nhds)
    · intro k j
      have h := clippedOrbitEnvelope_bounds f q B hq hB k j
      simpa only [abs_of_nonneg h.1] using h.2
    · intro k j
      rw [abs_of_nonneg (clippedOrbitEnvelope_bounds f q B hq hB (k + 1) j).1,
        abs_of_nonneg (clippedOrbitEnvelope_bounds f q B hq hB k (f j)).1,
        abs_zero, add_zero, clippedOrbitEnvelope_succ]
      exact min_le_right _ _
