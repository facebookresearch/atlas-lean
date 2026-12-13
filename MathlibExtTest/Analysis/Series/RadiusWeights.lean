/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.RadiusWeights
import Mathlib.Analysis.SpecificLimits.Basic

open Filter FormalMultilinearSeries MathlibExt.RadiusWeights
open scoped Topology NNReal ENNReal

namespace RadiusWeightsTest

private noncomputable def linear (n : ℕ) : ℝ := (n : ℝ) + 1
private lemma linear_pos (n : ℕ) : 0 < linear n := by unfold linear; positivity

private lemma linear_ratio : Tendsto (fun n ↦ ‖linear (n+1)‖ / ‖linear n‖) atTop (𝓝 1) := by
  have h := tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 1 1 (d := 1) one_ne_zero
  simp only [one_mul, div_one] at h
  apply h.congr; intro n
  rw [Real.norm_of_nonneg (linear_pos _).le, Real.norm_of_nonneg (linear_pos _).le]
  unfold linear; push_cast; ring

private lemma linear_radius : (ofScalars ℝ linear).radius = 1 := by
  simpa using ofScalars_radius_eq_inv_of_tendsto ℝ linear (r := 1) one_ne_zero linear_ratio

private lemma recip_radius : (ofScalars ℝ (fun n ↦ (linear n)⁻¹)).radius = 1 := by
  apply (ofScalars_radius_eq_of_tendsto ℝ _ (r := 1) one_ne_zero _).trans ENNReal.coe_one
  apply linear_ratio.congr; intro n; rw [norm_inv, norm_inv, inv_div_inv]

private lemma divide_preserves : ∀ a : ℕ → ℝ,
    (ofScalars ℝ (fun n ↦ a n * (linear n)⁻¹)).radius = (ofScalars ℝ a).radius := by
  apply (preserves_radius_iff_two_probes _).mpr
  refine ⟨recip_radius.ge, ?_⟩
  simpa [fun n ↦ (linear_pos n).ne'] using linear_radius.ge

-- Jiří Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.19, p. 245. The zero-constant
-- primitive divides the nth coefficient by n+1 and then shifts its degree up by one.
example (a : ℕ → ℝ) : let b : ℕ → ℝ := fun n ↦ match n with
      | 0 => 0
      | k+1 => a k / ((k : ℝ) + 1)
    (ofScalars ℝ b).radius = (ofScalars ℝ a).radius := by
  dsimp only; let b : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k+1 => a k / ((k : ℝ) + 1)
  let q := ofScalars ℝ (fun k ↦ a k * (linear k)⁻¹)
  have norms (n : ℕ) : ‖(ofScalars ℝ b).shift n‖ = ‖q n‖ := by
    simp [q, shift, b, linear, div_eq_mul_inv]
  change (ofScalars ℝ b).radius = _; rw [← radius_shift (ofScalars ℝ b)]
  calc _ = q.radius := le_antisymm (radius_le_of_le fun n ↦ (norms n).ge)
          (radius_le_of_le fun n ↦ (norms n).le)
       _ = _ := divide_preserves a

-- Conversely the preservation test reads the unit root limit off an unbounded weight.
example : Tendsto (fun n ↦ ((‖linear n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 1) := by
  apply (preserves_radius_iff_root_limit _).mp
  apply (preserves_radius_iff_two_probes _).mpr
  exact ⟨linear_radius.ge, by simpa [fun n ↦ (linear_pos n).ne'] using recip_radius.ge⟩

-- Complex geometric weights rotate the coefficients and halve every radius. The statement
-- includes infinite radius and radius zero, not only a finite positive input radius.
example (a : ℕ → ℂ) :
    (ofScalars ℂ (fun n ↦ a n * (2 * Complex.I)^n)).radius = (ofScalars ℂ a).radius / 2 := by
  apply radius_div_of_root_limit _ _ (2 : ℝ≥0) (by norm_num)
  apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
  have eq : ‖(2 : ℂ) * Complex.I‖₊ = 2 := by apply NNReal.eq; simp
  simp only [nnNorm_pow, eq, ← NNReal.rpow_natCast, ← NNReal.rpow_mul,
    mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), NNReal.rpow_one]

-- A zero at a single degree is harmless, even with alternating phase elsewhere.
example (a : ℕ → ℂ) : (ofScalars ℂ (fun n ↦ a n *
    (if n = 7 then 0 else Complex.I ^ n))).radius = (ofScalars ℂ a).radius := by
  apply (preserves_radius_iff_root_limit _).mpr _ a
  apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop 7] with n hn
  simp [hn.ne', nnNorm_pow]

private noncomputable def mask (n : ℕ) : ℝ := if n % 2 = 0 then 0 else 1

-- The two unpadded probes both have radius at least one for the odd-index mask, yet
-- its infinitely many holes destroy universal radius preservation.
example : 1 ≤ (ofScalars ℝ mask).radius ∧ 1 ≤ (ofScalars ℝ (fun n ↦ (mask n)⁻¹)).radius ∧
    ¬ (∀ a : ℕ → ℝ, (ofScalars ℝ (fun n ↦ a n * mask n)).radius = (ofScalars ℝ a).radius) := by
  have bd : 1 ≤ (ofScalars ℝ mask).radius := by
    apply (show (1 : ℝ≥0∞) = ↑(1 : ℝ≥0) from rfl).le.trans
    apply le_radius_of_bound _ 1; intro n; by_cases h : n % 2 = 0 <;> simp [mask, h]
  refine ⟨bd, ?_, ?_⟩
  · have eq (n : ℕ) : (mask n)⁻¹ = mask n := by by_cases h : n % 2 = 0 <;> simp [mask, h]
    simpa only [eq] using bd
  · intro H; have h := (preserves_radius_iff_root_limit mask).mp H
    have many := h.comp (show Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop from
      tendsto_atTop_mono (fun n ↦ by change n ≤ 2 * n; omega) tendsto_id)
    have z : Tendsto (fun n : ℕ ↦ ((‖mask (2*n)‖₊ ^ (1 / ((2*n : ℕ) : ℝ)) : ℝ≥0) : ℝ≥0∞))
        atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show mask (2 * n) = 0 by simp [mask], nnNorm_zero,
        NNReal.zero_rpow (by positivity : (1 : ℝ) / ((2 * n : ℕ) : ℝ) ≠ 0), ENNReal.coe_zero]
    exact zero_ne_one (tendsto_nhds_unique z many)

end RadiusWeightsTest
