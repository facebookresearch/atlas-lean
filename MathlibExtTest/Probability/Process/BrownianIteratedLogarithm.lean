/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianIteratedLogarithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sharp large-time thresholds and local square-root oscillations -/

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.BrownianIteratedLogarithm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- A slightly larger envelope eventually holds; both signs of a smaller envelope recur.
example (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P,
    let z (t : ℝ≥0) := B t ω / √(2 * (t : ℝ) * log (log t))
    (∀ᶠ t in atTop, |z t| < 1.01) ∧ (∃ᶠ t in atTop, 0.99 < z t) ∧
      (∃ᶠ t in atTop, z t < -0.99) := by
  filter_upwards [hB.iteratedLogarithm_atTop] with ω h
  intro z
  change limsup z atTop = 1 ∧ liminf z atTop = -1 at h
  have hu : atTop.IsBoundedUnder (· ≤ ·) z := by
    by_contra he; linarith [Real.limsup_of_not_isBoundedUnder he, h.1]
  have hl : atTop.IsBoundedUnder (· ≥ ·) z := by
    by_contra he; linarith [Real.liminf_of_not_isBoundedUnder he, h.2]
  refine ⟨?_, frequently_lt_of_lt_limsup hl.isCoboundedUnder_le (by linarith [h.1]),
    frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge (by linarith [h.2])⟩
  filter_upwards [eventually_lt_of_limsup_lt (show limsup z atTop < 1.01 by linarith [h.1]) hu,
    eventually_lt_of_lt_liminf (show -1.01 < liminf z atTop by linarith [h.2]) hl] with t ha hb
  exact abs_lt.mpr ⟨hb, ha⟩

-- At every integer start, on one event of probability one, no fixed multiple of √h
-- bounds even the positive increments for all sufficiently small h.
example (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ C : ℝ,
    ∃ᶠ h : ℝ≥0 in 𝓝[>] 0, C * √(h : ℝ) < B (n + h) ω - B n ω := by
  apply ae_all_iff.2; intro n
  filter_upwards [hB.iteratedLogarithm_right n] with ω hw C
  let z (h : ℝ≥0) := (B (n + h) ω - B n ω) / √(2 * (h : ℝ) * log (log (h : ℝ)⁻¹))
  have hz : limsup z (𝓝[>] 0) = 1 := hw.1
  have hco : (𝓝[>] (0 : ℝ≥0)).IsCoboundedUnder (· ≤ ·) z := by
    by_contra he; linarith [Real.limsup_of_not_isCoboundedUnder he]
  have hf := frequently_lt_of_lt_limsup hco (show 1 / 2 < limsup z (𝓝[>] 0) by rw [hz]; norm_num)
  have hi : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [NNReal.coe_inv] using NNReal.tendsto_coe_atTop.mpr
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ≥0))
  have hlogs := tendsto_log_atTop.comp (tendsto_log_atTop.comp hi)
  have hroot := tendsto_sqrt_atTop.comp
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 hlogs)
  have hr := (hroot.eventually_gt_atTop (max 0 (2 * C))).and self_mem_nhdsWithin
  refine (hf.and_eventually hr).mono ?_
  rintro t ⟨ht, hroot', hpos⟩
  have htr : 0 < (t : ℝ) := (show 0 < t from hpos)
  change max 0 (2 * C) < √(2 * log (log (t : ℝ)⁻¹)) at hroot'
  have hs := Real.sqrt_pos.2 htr
  have h2 := (le_max_left 0 (2 * C)).trans_lt hroot'
  have h3 := (le_max_right 0 (2 * C)).trans_lt hroot'
  change 1 / 2 < _ / √(2 * (t : ℝ) * log (log (t : ℝ)⁻¹)) at ht
  rw [show 2 * (t : ℝ) * log (log (t : ℝ)⁻¹) = (t : ℝ) * (2 * log (log (t : ℝ)⁻¹)) by ring,
    Real.sqrt_mul htr.le] at ht
  have := (lt_div_iff₀ (mul_pos hs h2)).mp ht
  linarith [mul_lt_mul_of_pos_left h3 hs]

end MathlibExtTest.Probability.BrownianIteratedLogarithm
