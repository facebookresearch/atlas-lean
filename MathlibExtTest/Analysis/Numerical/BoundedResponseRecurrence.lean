/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.BoundedResponseRecurrence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Topology BigOperators

private noncomputable def slowGain (n : ℕ) : ℝ := (n + 1) / (n + 2)
private noncomputable def smallInput (n : ℕ) : ℝ := 1 / (n + 2)

private theorem slowGain_nonneg (n : ℕ) : 0 ≤ slowGain n :=
  div_nonneg (by positivity) (by positivity)

private theorem slowProduct (N n : ℕ) :
    (∏ k ∈ Finset.range n, slowGain (N + k)) = ((N : ℝ) + 1) / ((↑(N + n) : ℝ) + 1) := by
  induction n with
  | zero => simp [div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    change ((N : ℝ) + 1) / ((↑(N + n) : ℝ) + 1) *
      (((↑(N + n) : ℝ) + 1) / ((↑(N + n) : ℝ) + 2)) =
      ((N : ℝ) + 1) / ((↑(N + n.succ) : ℝ) + 1)
    rw [div_mul_div_cancel₀ (by positivity), Nat.add_succ, Nat.cast_succ]
    congr 1
    ring

private theorem shiftCofinal (N : ℕ) : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
  exact hn.trans (by simpa only [Nat.add_comm] using Nat.le_add_right n N)

private theorem slowDecay (N : ℕ) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, slowGain (N + k)) atTop (𝓝 0) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (shiftCofinal N)).const_mul ((N : ℝ) + 1)
  simpa only [Function.comp_apply, mul_zero, mul_one_div, ← slowProduct] using h

private theorem smallInput_tends : Tendsto smallInput atTop (𝓝 0) := by
  have shifted := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (shiftCofinal 1)
  change Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((↑(1 + n) : ℝ) + 1)) atTop (𝓝 0) at shifted
  have eq (n : ℕ) : (1 : ℝ) / ((↑(1 + n) : ℝ) + 1) = smallInput n := by
    rw [Nat.cast_add, Nat.cast_one, smallInput]
    congr 1
    ring
  simpa only [eq] using shifted

private theorem slowStep (n : ℕ) : (1 : ℝ) ≤ slowGain n * 1 + smallInput n := by
  rw [mul_one, slowGain, smallInput, ← add_div]
  change (1 : ℝ) ≤ ((n : ℝ) + 1 + 1) / ((n : ℝ) + 2)
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, div_self (by positivity)]

-- Despite restarted homogeneous decay, the vanishing input keeps the state at one.
example : ¬ ∃ C : ℝ, ∀ n, recurrenceUnitResponse slowGain n ≤ C := by
  rintro ⟨C, hC⟩
  have limit := tendsto_zero_of_boundedUnitResponse (fun _ ↦ 1) slowGain smallInput
    (fun _ ↦ zero_le_one) slowGain_nonneg slowStep slowDecay hC smallInput_tends
  exact one_ne_zero (tendsto_const_nhds_iff.mp limit)
