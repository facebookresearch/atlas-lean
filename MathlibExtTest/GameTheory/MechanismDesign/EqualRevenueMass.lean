/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EqualRevenueMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The largest feasible mass for two refusal functions

* **`P ≡ 1`** (no other buyer accepts): starting from `b₀ = 0` the largest mass is `1`.
  No price attains revenue `1`: `H 1 p = p / (p + 1) < 1` for every `p > 1`.
* **A nonconstant refusal product**: two independent buyers each buy with probability `1 / (4p)` at
  `p > 1`, giving revenue `1/4` each. Both refuse with probability `P(p) = (1 - 1/(4p))²`.
  From `b₀ = 0` the maximal mass is `1/2`, and again no price attains revenue `1`:
  `H (1/2) p = 1 - (9/16) / (p + 1/2)`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.EqualRevenueMass

open MathlibExt.GameTheory.MechanismDesign.EqualRevenueMass

/-! ### `P ≡ 1` -/

private theorem H_one (b p : ℝ) : eqRevH (fun _ => 1) b p = p - p ^ 2 / (p + b) := by
  rw [eqRevH_eq]
  simp only [mul_one]

private theorem one_le : ∀ p : ℝ, 1 < p → (fun _ => (1 : ℝ)) p ≤ 1 := fun _ _ => le_rfl

private theorem feasible_zero : ∀ p : ℝ, 1 < p → eqRevH (fun _ => 1) 0 p ≤ 1 := fun p hp => by
  rw [H_one, add_zero, pow_two, mul_div_assoc, div_self (by linarith : (0 : ℝ) < p).ne', mul_one]
  linarith

/-- The additional buyer has limiting, not constant, posted-price revenue. -/
example : eqRevH (fun _ => 1) 1 2 = 2 / 3 ∧ eqRevH (fun _ => 1) 1 3 = 3 / 4 := by
  norm_num [eqRevH]

/-- **No price attains revenue `1` at mass `1`.** -/
example : ∀ p : ℝ, 1 < p → eqRevH (fun _ => 1) 1 p < 1 := fun p hp => by
  have hpos : 0 < p + 1 := by linarith
  rw [H_one]
  have : p - 1 < p ^ 2 / (p + 1) := by
    rw [lt_div_iff₀ hpos]
    nlinarith
  linarith

/-- **The maximal mass for `P ≡ 1` is exactly `1`.** -/
example : ∃ b : ℝ, b = 1 ∧ (∀ p, 1 < p → eqRevH (fun _ => 1) b p ≤ 1) ∧
    ∀ η, 0 < η → ∃ p, 1 < p ∧ 1 - η ≤ eqRevH (fun _ => 1) b p := by
  obtain ⟨b, hb0, hb1, hfeas, htight, -⟩ := exists_maximal_mass one_le le_rfl feasible_zero
  refine ⟨b, le_antisymm hb1 ?_, hfeas, htight⟩
  by_contra h
  have hlt : b < 1 := not_le.1 h
  obtain ⟨p, hp, hle⟩ := htight ((1 - b) / 2) (by linarith)
  have hpos : 0 < p + b := by linarith
  rw [H_one] at hle
  -- `H b p = p b / (p + b) ≤ b`
  have hcap : p - b ≤ p ^ 2 / (p + b) := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg b]
  linarith

/-! ### A nonconstant refusal product -/

/-- The refusal product at `p > 1` for two independent buyers whose sale probabilities are `1/(4p)`. -/
private noncomputable def P (p : ℝ) : ℝ := (1 - 1 / (4 * p)) * (1 - 1 / (4 * p))

private theorem P_le_one : ∀ p : ℝ, 1 < p → P p ≤ 1 := fun p hp => by
  have h4 : 0 < 4 * p := by linarith
  have ht0 : 0 ≤ 1 / (4 * p) := (one_div_pos.2 h4).le
  have ht1 : 1 / (4 * p) ≤ 1 := by rw [div_le_one h4]; linarith
  unfold P
  nlinarith

private theorem sq_P {p : ℝ} (hp : 0 < p) : p ^ 2 * P p = (p - 1 / 4) ^ 2 := by
  have hq : p * (1 / (4 * p)) = 1 / 4 := by
    rw [mul_one_div, div_eq_iff (mul_pos (by norm_num : (0 : ℝ) < 4) hp).ne']
    ring
  have h : p * (1 - 1 / (4 * p)) = p - 1 / 4 := by rw [mul_sub, mul_one, hq]
  rw [← h]
  unfold P
  ring

private theorem H_P {b p : ℝ} (hp : 0 < p) : eqRevH P b p = p - (p - 1 / 4) ^ 2 / (p + b) := by
  rw [eqRevH_eq, sq_P hp]

private theorem feasible_zero_P : ∀ p : ℝ, 1 < p → eqRevH P 0 p ≤ 1 := fun p hp => by
  have hpos : 0 < p + 0 := by linarith
  rw [H_P (by linarith : (0 : ℝ) < p)]
  have : p - 1 ≤ (p - 1 / 4) ^ 2 / (p + 0) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

/-- **No price attains revenue `1` at mass `1/2`.** -/
example : ∀ p : ℝ, 1 < p → eqRevH P (1 / 2) p < 1 := fun p hp => by
  have hpos : 0 < p + 1 / 2 := by linarith
  rw [H_P (by linarith : (0 : ℝ) < p)]
  have : p - 1 < (p - 1 / 4) ^ 2 / (p + 1 / 2) := by
    rw [lt_div_iff₀ hpos]
    nlinarith
  linarith

/-- **The maximal mass for the refusal product is exactly `1/2`.** -/
example : ∃ b : ℝ, b = 1 / 2 ∧ (∀ p, 1 < p → eqRevH P b p ≤ 1) ∧
    ∀ η, 0 < η → ∃ p, 1 < p ∧ 1 - η ≤ eqRevH P b p := by
  obtain ⟨b, hb0, -, hfeas, htight, -⟩ := exists_maximal_mass P_le_one le_rfl feasible_zero_P
  refine ⟨b, le_antisymm ?_ ?_, hfeas, htight⟩
  · -- a mass above `1/2` is infeasible at the price `1 + 9/(8 (b - 1/2))`
    by_contra h
    have hd : 0 < 8 * (b - 1 / 2) := by linarith [not_le.1 h]
    obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = 1 + 9 / (8 * (b - 1 / 2)) := ⟨_, rfl⟩
    have hprod : (p - 1) * (8 * (b - 1 / 2)) = 9 := by
      rw [hp_def, add_sub_cancel_left, div_mul_cancel₀ _ hd.ne']
    have hp1 : 1 < p := by
      rw [hp_def]
      linarith [div_pos (by norm_num : (0 : ℝ) < 9) hd]
    have hf := hfeas p hp1
    have hpos : 0 < p + b := by linarith
    rw [H_P (by linarith : (0 : ℝ) < p)] at hf
    have : (p - 1 / 4) ^ 2 / (p + b) < p - 1 := by
      rw [div_lt_iff₀ hpos]
      nlinarith
    linarith
  · -- a mass below `1/2` keeps every revenue at most `1 - (1/2 - b)`
    by_contra h
    have hlt : b < 1 / 2 := not_le.1 h
    obtain ⟨p, hp, hle⟩ := htight ((1 / 2 - b) / 2) (by linarith)
    have hpos : 0 < p + b := by linarith
    rw [H_P (by linarith : (0 : ℝ) < p)] at hle
    have hcap : p - 1 / 2 - b ≤ (p - 1 / 4) ^ 2 / (p + b) := by
      rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg b]
    linarith

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.EqualRevenueMass.exists_maximal_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_maximal_mass

/--
info: 'MathlibExt.GameTheory.MechanismDesign.EqualRevenueMass.le_one_of_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_one_of_feasible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.EqualRevenueMass.eqRevH_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqRevH_sub_le

end MathlibExtTest.GameTheory.MechanismDesign.EqualRevenueMass
