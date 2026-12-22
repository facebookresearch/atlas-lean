/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.OrbitEnvelopeFading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

private noncomputable def spatial (i : ℕ) : ℝ := 2 ^ i
private noncomputable def decaying (k i : ℕ) : ℝ := spatial i * (1 / 2 : ℝ) ^ k

private theorem spatial_nonnegative (i : ℕ) : 0 ≤ spatial i := by
  unfold spatial
  positivity

private theorem spatial_succ (i : ℕ) : spatial i.succ = 2 * spatial i := by
  unfold spatial
  rw [pow_succ, mul_comm]

example (i : ℕ) : Tendsto (fun k ↦ decaying k i) atTop (𝓝 0) := by
  refine tendsto_zero_of_damped_orbit_envelope Nat.succ spatial decaying (fun _ _ ↦ 0)
    (q := 1 / 4) (by norm_num) (by norm_num) ?_ ?_ (fun _ ↦ tendsto_const_nhds) i ?_
  · intro k j
    unfold decaying
    rw [abs_of_nonneg (mul_nonneg (spatial_nonnegative j) (by positivity))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) (n := k))
      (spatial_nonnegative j)
  · intro k j
    change |spatial j * (1 / 2 : ℝ) ^ (k + 1)| ≤
      (1 / 4 : ℝ) * |spatial j.succ * (1 / 2 : ℝ) ^ k| + |(0 : ℝ)|
    have hleft : 0 ≤ spatial j * (1 / 2 : ℝ) ^ (k + 1) :=
      mul_nonneg (spatial_nonnegative j) (by positivity)
    have hright : 0 ≤ spatial j.succ * (1 / 2 : ℝ) ^ k :=
      mul_nonneg (spatial_nonnegative j.succ) (by positivity)
    rw [abs_of_nonneg hleft, abs_of_nonneg hright, abs_zero, add_zero, spatial_succ, pow_succ]
    exact le_of_eq (by ring)
  · exact tendsto_zero_damped_orbit_envelope_of_growth Nat.succ spatial (q := 1 / 4) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) spatial_nonnegative
      (fun j ↦ (spatial_succ j).le) i

-- These coordinate bounds cannot be replaced by one finite spatial bound.
example (M : ℝ) : ∃ i : ℕ, M < |decaying 0 i| := by
  obtain ⟨i, hi⟩ := exists_nat_gt M
  have lower (j : ℕ) : (j : ℝ) + 1 ≤ spatial j := by
    induction j with
    | zero => norm_num [spatial]
    | succ j ih =>
      rw [Nat.cast_succ, spatial_succ]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
  refine ⟨i, ?_⟩
  simp only [decaying, pow_zero, mul_one, abs_of_nonneg (spatial_nonnegative i)]
  linarith [lower i]

-- At effective factor one, a nonzero stationary trajectory satisfies the step.
example :
    (∀ k i : ℕ, |(fun _ j ↦ spatial j) (k + 1) i| ≤
      (1 / 2 : ℝ) * |(fun _ j ↦ spatial j) k i.succ|) ∧
    ¬ Tendsto (fun _ : ℕ ↦ spatial 0) atTop (𝓝 0) := by
  constructor
  · intro k i
    change |spatial i| ≤ (1 / 2 : ℝ) * |spatial i.succ|
    rw [abs_of_nonneg (spatial_nonnegative i), abs_of_nonneg (spatial_nonnegative i.succ),
      spatial_succ]
    exact le_of_eq (by ring)
  · rw [tendsto_const_nhds_iff]
    norm_num [spatial]
