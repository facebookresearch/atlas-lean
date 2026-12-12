/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.VanishingScaledTail

open Set MeasureTheory Real Filter
open scoped Topology

-- Cutting off the function at exp(-1) leaves exactly log 2 units of integral.
example : (∫ x in exp (-1)..1, 1 / (x * (1 - log x))) = log 2 := by
  have ha : exp (-1) ∈ Ioc (0 : ℝ) 1 := ⟨exp_pos _, exp_le_one_iff.mpr (by norm_num)⟩
  simpa [log_exp, one_add_one_eq_two] using reciprocal_log_mass_and_tail.1 _ ha

-- At level exp(1), the scaled mass of the non-strict superlevel set is at most one half.
example : exp 1 * volume.real (Icc (0 : ℝ) 1 ∩ {x | exp 1 ≤ 1 / (x * (1 - log x))}) ≤ 1 / 2 := by
  have ht : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  simpa [log_exp, one_add_one_eq_two] using reciprocal_log_mass_and_tail.2 _ ht

-- Even measurability and the unit interval do not make the scaled-tail test sufficient.
example : ¬∀ f : ℝ → ℝ, Measurable f → (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) →
    Tendsto (fun t : ℝ ↦ t * volume.real (Icc (0 : ℝ) 1 ∩ {x | t ≤ f x})) atTop (𝓝 0) →
    IntegrableOn f (Icc 0 1) := by
  obtain ⟨f, hm, hp, hi, ht⟩ := exists_not_integrableOn_unitInterval_scaled_tail_tendsto_zero
  exact fun h ↦ hi (h f hm hp ht)
