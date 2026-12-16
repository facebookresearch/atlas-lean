/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.DecreasingIntegralTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Real Filter Topology MeasureTheory intervalIntegral

-- Test the rate on an exponential with finite, nonzero improper integral.
example : Tendsto (fun t : ℝ => t * exp (-t)) atTop (𝓝 0) := by
  apply tendsto_mul_of_antitone_integral (L := 1)
    (fun _ _ _ _ hab => exp_le_exp.mpr (neg_le_neg hab)) (fun _ _ => (exp_pos _).le)
  simp only [integral_comp_neg exp, integral_exp, neg_zero, exp_zero]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero

-- At the non-strict monotonicity boundary the constant-one integrand precludes a finite limit.
example : ¬ ∃ L : ℝ, Tendsto (fun b : ℝ => ∫ _ in 0..b, (1 : ℝ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h := tendsto_zero_of_antitone_integral (f := fun _ => 1)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ => zero_le_one) hL
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

-- The counterexample rules out every finite limit, not just zero.
example : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
    ∀ L : ℝ, ¬ Tendsto (fun b => ∫ x in 0..b, f x) atTop (𝓝 L) := by
  obtain ⟨f, _, ha, hz, hd⟩ := exists_antitone_tendsto_zero_integral_atTop
  exact ⟨f, ha, hz, not_tendsto_nhds_of_tendsto_atTop hd⟩
