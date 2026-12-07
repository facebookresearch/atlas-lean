/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Support of Lebesgue measure on a closed interval

For `a < b`, Lebesgue measure restricted to `[a, b]`, the law of the uniform distribution on
`[a, b]` up to the factor `b - a`, has support `[a, b]`.

## Main results

* `MathlibExt.MeasureTheory.support_volume_restrict_Icc`: the support of the restriction of
  Lebesgue measure to `[a, b]` is `[a, b]`.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.MeasureTheory

/-- **Support of Lebesgue measure on a closed interval.** For real `a < b`, the support of
Lebesgue measure restricted to `[a, b]` is `[a, b]`.

Source: derived here. -/
theorem support_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    ((volume : Measure ℝ).restrict (Icc a b)).support = Icc a b := by
  apply subset_antisymm
  · refine Measure.support_restrict_subset.trans ?_
    rw [closure_Icc]
    exact inter_subset_left
  · have hsub : Ioo a b ⊆ ((volume : Measure ℝ).restrict (Icc a b)).support := by
      intro x hx
      apply Measure.interior_inter_support
      rw [interior_Icc, Measure.support_eq_univ]
      exact ⟨hx, mem_univ x⟩
    have := closure_minimal hsub Measure.isClosed_support
    rwa [closure_Ioo hab.ne] at this

end MathlibExt.MeasureTheory
