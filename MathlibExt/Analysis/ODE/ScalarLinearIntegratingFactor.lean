/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniqueness for scalar linear equations through an integrating factor

Two solutions of `y' = k t - c t y` on a compact interval `[a, b]` that agree at `a` agree on
`[a, b]`, provided `c` has an antiderivative `A` there. Neither `c` nor `k` needs to be continuous
or bounded, and the derivatives are one-sided at the endpoints (`HasDerivWithinAt` on `[a, b]`).
This complements `MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul`, which assumes `c` continuous and
two-sided derivatives.

## Main results

* `MathlibExt.Analysis.ODE.eqOn_Icc_of_hasDerivWithinAt_linear`: the statement above.

## Implementation notes

The integrating factor `e^{A t}` makes `e^{A t} (f t - g t)` have derivative `0` on `[a, b]`,
so it is constant there (`constant_of_has_deriv_right_zero`).
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Uniqueness for scalar linear equations through an integrating factor.** Let `a b : ℝ` and
`A c k f g : ℝ → ℝ`. Suppose that at every `t ∈ [a, b]`, within `[a, b]`, `A` has derivative
`c t`, `f` has derivative `k t - c t * f t` and `g` has derivative `k t - c t * g t`. If
`f a = g a`, then `f t = g t` for every `t ∈ [a, b]`.

Source: standard (the integrating factor `e^{A}` for a linear equation; W. E. Boyce and
R. C. DiPrima, Elementary Differential Equations and Boundary Value Problems, Section 2.1); stated
here for one-sided derivatives and coefficients with an antiderivative. -/
theorem eqOn_Icc_of_hasDerivWithinAt_linear {a b : ℝ} {A c k f g : ℝ → ℝ}
    (hA : ∀ t ∈ Icc a b, HasDerivWithinAt A (c t) (Icc a b) t)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (k t - c t * f t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (k t - c t * g t) (Icc a b) t) (h0 : f a = g a) :
    EqOn f g (Icc a b) := by
  set D : ℝ → ℝ := fun t => Real.exp (A t) * (f t - g t) with hDdef
  have hD : ∀ t ∈ Icc a b, HasDerivWithinAt D 0 (Icc a b) t := by
    intro t ht
    have := (hA t ht).exp.mul ((hf t ht).sub (hg t ht))
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hDc : ContinuousOn D (Icc a b) := fun t ht => (hD t ht).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hDc fun t ht =>
    (hD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  intro t ht
  have h1 := hconst t ht
  simp only [hDdef, h0, sub_self, mul_zero] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  linarith

end MathlibExt.Analysis.ODE
