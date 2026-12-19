/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.UnboundedUnitResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

private noncomputable def alternatingGain (n : ℕ) : ℝ := if n % 2 = 0 then 4 else 1 / 2

private noncomputable def unit (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 => alternatingGain k * unit k + 1

private theorem alternatingGain_nonneg (n : ℕ) : 0 ≤ alternatingGain n := by
  unfold alternatingGain
  split <;> norm_num

private theorem evenGain (n : ℕ) : alternatingGain (n + n) = 4 := by
  have h : (n + n) % 2 = 0 := by omega
  simp [alternatingGain, h]

private theorem oddGain (n : ℕ) : alternatingGain (n + n + 1) = 1 / 2 := by
  have h : (n + n + 1) % 2 ≠ 0 := by omega
  simp [alternatingGain, h]

private theorem evenUnit_lower (n : ℕ) : (n : ℝ) ≤ unit (n + n) := by
  induction n with
  | zero => norm_num [unit]
  | succ n ih =>
    have h : n.succ + n.succ = (n + n + 1) + 1 := by omega
    rw [h, unit, unit, oddGain, evenGain, Nat.cast_succ]
    linarith [show (0 : ℝ) ≤ n by positivity]

-- A decreasing step in the unit response does not prevent unbounded growth.
example : unit 4 < unit 3 := by
  norm_num [unit, alternatingGain]

example : ∃ e x : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
    x 0 = 0 ∧ (∀ n, x (n + 1) = alternatingGain n * x n + e n) ∧ (∀ n, 0 ≤ x n) ∧
      ∀ N, ∃ n ≥ N, (1 / 2 : ℝ) ≤ x n := by
  apply exists_vanishing_input_of_unbounded_unit_response alternatingGain unit
    alternatingGain_nonneg rfl (fun _ ↦ rfl)
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨n + n, hn.trans_le (evenUnit_lower n)⟩
