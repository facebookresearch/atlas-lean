/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Macro.GovernmentDebtMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for affine recurrences by the size of the multiplier

Independent checks cover unit-root drift and its constant exception, a negative unstable
multiplier with both types of initial value, and the two possible behaviors at `a = -1`.
-/

open Filter Topology
open MathlibExt.AffineRecurrence
open MathlibExt.Economics.Macro.GovernmentDebtConvergence

private noncomputable def drift (t : ℕ) : ℝ := 3 + (t : ℝ)

example : (∀ t, drift (t + 1) = 1 * drift t + 1) ∧
    ¬ (∃ L, Tendsto drift atTop (𝓝 L)) := by
  constructor
  · intro t
    simp only [drift, Nat.cast_add, Nat.cast_one, one_mul]
    ring
  · rintro ⟨L, hL⟩
    have hcast : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hgrow : Tendsto drift atTop atTop :=
      tendsto_atTop_mono (fun t => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)) hcast
    exact not_tendsto_nhds_of_tendsto_atTop hgrow L hL

example :
    let b : ℕ → ℝ := fun _ => 3
    (∀ t, b (t + 1) = 1 * b t + 0) ∧ Tendsto b atTop (𝓝 3) :=
  ⟨fun _ => by norm_num, tendsto_const_nhds⟩

private noncomputable def unstable (t : ℕ) : ℝ := 2 + (-2) ^ t

example : (∀ t, unstable (t + 1) = -2 * unstable t + 6) ∧
    (∀ x : ℝ, x = -2 * x + 6 ↔ x = 2) ∧
    (∀ t, unstable t - 2 = (-2) ^ t) ∧
    Tendsto (fun t => |unstable t - 2|) atTop atTop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    simp only [unstable, pow_succ]
    ring
  · intro x
    constructor <;> intro hx <;> linarith only [hx]
  · intro t
    simp [unstable]
  · apply tendsto_atTop_of_geom_le (c := (2 : ℝ))
    · norm_num [unstable]
    · norm_num
    · intro t
      simp only [unstable, add_sub_cancel_left, pow_succ, abs_mul, abs_neg]
      rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num), mul_comm 2]

example :
    let b : ℕ → ℝ := fun _ => 2
    (∀ t, b (t + 1) = -2 * b t + 6) ∧ (∀ t, b t = 6 / (1 - (-2))) :=
  ⟨fun _ => by norm_num, fun _ => by norm_num⟩

private noncomputable def alternating (t : ℕ) : ℝ := if t % 2 = 0 then 3 else 5

example : (∀ t, alternating (t + 1) = -1 * alternating t + 8) ∧
    (∀ t, alternating (2 * t) = 3 ∧ alternating (2 * t + 1) = 5) := by
  constructor
  · intro t
    by_cases ht : t % 2 = 0
    · have ht' : (t + 1) % 2 ≠ 0 := by omega
      norm_num [alternating, ht, ht']
    · have ht' : (t + 1) % 2 = 0 := by omega
      norm_num [alternating, ht, ht']
  · intro t
    have heven : (2 * t) % 2 = 0 := by omega
    simp [alternating, heven]

example :
    let b : ℕ → ℝ := fun _ => 4
    (∀ t, b (t + 1) = -1 * b t + 8) ∧
      (∀ t, b (2 * t) = 8 / 2 ∧ b (2 * t + 1) = 8 / 2) :=
  ⟨fun _ => by norm_num, fun _ => by norm_num⟩

-- A client extracts the negative-unit branch to compute the first two updates.
example {b : ℕ → ℝ} (hb : IsAffineRecurrence (-1) 8 b) (h0 : b 0 = 3) :
    b 1 = 5 ∧ b 2 = 3 := by
  have hAlt := (affineRecurrence_by_multiplier hb).2.2 rfl
  have h1 := (hAlt 0).2
  have h2 := (hAlt 1).1
  norm_num [h0] at h1 h2
  exact ⟨h1, h2⟩
