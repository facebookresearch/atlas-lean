/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.HalfinWhittStaffing

/-! # Integer staffing beyond bounded rounding errors -/

open Filter Finset Real ProbabilityTheory
open scoped Topology

private noncomputable abbrev servers (a : ℝ) := ⌈a + √a + √(√a)⌉₊

-- An unbounded extra fourth-root margin does not change the square-root limit at beta = 1.
example :
    let C := fun (n : ℕ) (a : ℝ) ↦
      let u := a ^ n / ((n.factorial : ℝ) * (1 - a / n))
      u / ((∑ j ∈ range n, a ^ j / j.factorial) + u)
    (∀ᶠ a in atTop, a < (servers a : ℝ)) ∧
      Tendsto (fun a ↦ C (servers a) a) atTop
        (𝓝 (1 + BerryEsseenModel.normalCDF 1 / gaussianPDFReal 0 1 1)⁻¹) := by
  intro C
  have hq : Tendsto (fun a : ℝ ↦ √(√a) / √a) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    change (√(√a))⁻¹ = √(√a) / √a
    field_simp [(sqrt_pos.2 ha).ne', (sqrt_pos.2 (sqrt_pos.2 ha)).ne']
    rw [sq_sqrt (sqrt_nonneg a)]
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).add hq).add
    (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  simp only [add_zero] at hu
  have hs : Tendsto (fun a ↦ ((servers a : ℝ) - a) / √a) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      apply (le_div_iff₀ (sqrt_pos.2 ha)).mpr
      linarith [Nat.le_ceil (a + √a + √(√a)), sqrt_nonneg (√a)]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      change ((servers a : ℝ) - a) / √a ≤ 1 + √(√a) / √a + (√a)⁻¹
      rw [div_le_iff₀ (sqrt_pos.2 ha)]; field_simp [(sqrt_pos.2 ha).ne']
      have h := Nat.ceil_lt_add_one (show 0 ≤ a + √a + √(√a) by positivity)
      linarith
  simpa only [one_mul] using ((halfin_whitt_integer_staffing one_pos).1 servers).2 hs
