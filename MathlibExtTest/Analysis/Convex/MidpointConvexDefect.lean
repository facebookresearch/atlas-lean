/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.MidpointConvexDefect
import Mathlib.Tactic.Linarith

namespace MathlibExtTest.Analysis.Convex

open MathlibExt.Analysis.Convex Set

-- Zero error gives actual convexity, without continuity or a norm on the ambient space.
example {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s)
    (f : E → ℝ) (hb : ∀ x ∈ s, ∀ y ∈ s, BddAbove (f '' segment ℝ x y))
    (hm : ∀ x ∈ s, ∀ y ∈ s, f ((1 / 2 : ℝ) • (x + y)) ≤ (f x + f y) / 2) :
    ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb' hab
  have hsub := hs.segment_subset hx hy
  have mid : ∀ u ∈ segment ℝ x y, ∀ v ∈ segment ℝ x y,
      f ((1 / 2 : ℝ) • (u + v)) ≤ (f u + f v) / 2 + 0 := by
    intro u hu v hv
    rw [add_zero]
    exact hm u (hsub hu) v (hsub hv)
  have h := segment_le_of_midpoint_defect f x y 0 (hb x hx y hy) mid
    (show b ∈ Icc (0 : ℝ) 1 from ⟨hb', by linarith⟩)
  simpa only [show 1 - b = a by linarith, mul_zero, add_zero, smul_eq_mul] using h

-- Combining both results gives the least uniform bound for continuous functions
-- with zero endpoints and midpoint error at most one on the unit interval.
example : IsLeast {C : ℝ | ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → f 1 = 0 →
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f ((x + y) / 2) ≤ (f x + f y) / 2 + 1) →
    ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ C} 2 := by
  constructor
  · intro f hf h0 h1 hm t ht
    have hs : segment ℝ (0 : ℝ) 1 = Icc 0 1 := segment_eq_Icc zero_le_one
    have hb : BddAbove (f '' segment ℝ 0 1) := by
      rw [hs]
      exact isCompact_Icc.bddAbove_image hf.continuousOn
    have h := segment_le_of_midpoint_defect f 0 1 1 hb (by
      rw [hs]
      intro x hx y hy
      rw [smul_eq_mul, one_div, inv_mul_eq_div]
      exact hm x hx y hy) ht
    simpa [h0, h1, smul_eq_mul] using h
  · intro C hC
    by_contra! h
    obtain ⟨f, hf, h0, h1, hm, t, ht, hgt⟩ := midpoint_defect_factor_sharp h
    exact hgt.not_ge (hC f hf h0 h1 hm t (Ioo_subset_Icc_self ht))

end MathlibExtTest.Analysis.Convex
