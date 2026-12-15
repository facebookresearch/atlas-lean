/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Continuous functions with an affine primitive

If the primitive `x ↦ ∫ t in a..x, f t` of a continuous function `f : ℝ → ℝ` is affine,
`c + m * x`, on an interval `[a, b]` with `a < b`, then `f` is the constant `m` on `[a, b]`:
by the fundamental theorem of calculus at the interior points, and by continuity at the
endpoints.

## Main results

* `MathlibExt.eqOn_Icc_of_integral_eq_affine`: a continuous function whose primitive is affine
  on `[a, b]` is constant on `[a, b]`.
-/

@[expose] public section

namespace MathlibExt

open Set

/-- **A continuous function with an affine primitive is constant.** Let `f : ℝ → ℝ` be
continuous and `a < b`. If `∫ t in a..x, f t = c + m * x` for every `x ∈ [a, b]`, then
`f x = m` for every `x ∈ [a, b]`.

Source: derived here, from the fundamental theorem of calculus. -/
theorem eqOn_Icc_of_integral_eq_affine {f : ℝ → ℝ} (hf : Continuous f) {a b c m : ℝ}
    (hab : a < b) (h : ∀ x ∈ Icc a b, ∫ t in a..x, f t = c + m * x) :
    ∀ x ∈ Icc a b, f x = m := by
  have hIoo : ∀ x ∈ Ioo a b, f x = m := by
    intro x hx
    have h1 : HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x :=
      (hf.integral_hasStrictDerivAt a x).hasDerivAt
    have h2 : HasDerivAt (fun y ↦ c + m * y) m x := by
      simpa using ((hasDerivAt_id x).const_mul m).const_add c
    have heq : (fun y ↦ ∫ t in a..y, f t) =ᶠ[nhds x] fun y ↦ c + m * y :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        h y (Ioo_subset_Icc_self hy)
    exact h1.unique (h2.congr_of_eventuallyEq heq)
  intro x hx
  rw [← closure_Ioo hab.ne] at hx
  exact ((isClosed_eq hf continuous_const).closure_subset_iff.mpr hIoo) hx

end MathlibExt
