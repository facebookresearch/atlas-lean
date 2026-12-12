/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.EntireRealAxis

open Filter Set Topology Complex
open scoped ComplexConjugate

-- The derived symmetry also determines values away from the real axis.
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (h : ∃ᶠ x : ℝ in 𝓝[≠] 0, (f x).im = 0) : f (-I) = conj (f I) := by
  simpa using conj_symm_of_frequently_real hf h I

-- Neither the test point nor the endpoints need to belong to the original interval.
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, (f x).im = 0) : (f (-3)).im = 0 := by
  simpa using real_on_real_of_real_on_interval hf zero_lt_one h (-3)

-- A single nonreal value on the real line rules out reality on every nonempty interval.
example {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) {t : ℝ} (ht : (f t).im ≠ 0)
    {a b : ℝ} (hab : a < b) : ¬ ∀ x ∈ Ioo a b, (f x).im = 0 :=
  fun h => ht (real_on_real_of_real_on_interval hf hab h t)

-- At just one point, the entire function z ↦ iz gives the wrong conclusion at one.
example : (I * 0).im = 0 ∧ (I * 1).im ≠ 0 := by simp
