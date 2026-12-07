/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.TwoPointMixture
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for two-point mixtures and the signs of two means

* For `f x = x` and `g x = -x` on `ℝ`, no two-point mixture lowers both means, the combination
  with `θ = 1/2` vanishes, and every probability measure with a negative mean of `f` has a
  nonnegative mean of `g`.
* For `f = g = id`, the point mass at `-1` lowers both means: the hypothesis of
  `integral_nonneg_of_twoPoint` fails there, and so does its conclusion.
-/

open MeasureTheory Set

namespace MathlibExtTest.MeasureTheory.Integral.TwoPointMixture

-- No two-point mixture lowers the means of both `x ↦ x` and `x ↦ -x`.
private theorem twoPoint_id_neg : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ),
    ∀ ρ ∈ Icc (0 : ℝ) 1, ρ * x + (1 - ρ) * y < 0 → 0 ≤ ρ * -x + (1 - ρ) * -y := by
  intro x _ y _ ρ _ h
  linarith

/-- A separating combination for `x ↦ x` and `x ↦ -x` exists. -/
example : ∃ θ ∈ Icc (0 : ℝ) 1, ∀ x ∈ (univ : Set ℝ), 0 ≤ θ * x + (1 - θ) * -x :=
  exists_mixture_nonneg_of_twoPoint (f := fun x : ℝ => x) (g := fun x => -x) twoPoint_id_neg

/-- A negative mean of `x ↦ x` forces a nonnegative mean of `x ↦ -x`. -/
example {ν : Measure ℝ} [IsProbabilityMeasure ν] (hf : Integrable (fun x : ℝ => x) ν)
    (hneg : ∫ x, x ∂ν < 0) : 0 ≤ ∫ x, -x ∂ν :=
  integral_nonneg_of_twoPoint (f := fun x : ℝ => x) (g := fun x => -x) twoPoint_id_neg
    (Filter.Eventually.of_forall fun x => mem_univ x) hf hf.neg hneg

/-- For `f = g = id`, the point mass at `-1` lowers both means. -/
example : ¬ (∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ), ∀ ρ ∈ Icc (0 : ℝ) 1,
      ρ * x + (1 - ρ) * y < 0 → 0 ≤ ρ * x + (1 - ρ) * y) ∧
    ∫ x, x ∂(Measure.dirac (-1 : ℝ)) < 0 := by
  refine ⟨fun h => ?_, by simp⟩
  have := h (-1) (mem_univ _) (-1) (mem_univ _) 1 ⟨zero_le_one, le_rfl⟩ (by norm_num)
  norm_num at this

end MathlibExtTest.MeasureTheory.Integral.TwoPointMixture
