/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Analysis/Calculus/Taylor.lean` (Mathlib):
Copyright (c) 2022 Moritz Doll. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Moritz Doll
-/

module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Error of the one-sided difference quotient

The degree-one Taylor expansion gives an exact error formula for the one-sided difference
quotient, for either sign of the nonzero step. At the expansion endpoint, interval regularity
alone gives a derivative within the interval; at the strictly interior remainder point one can
use the ordinary second derivative.

## References

* D. Levy, *Introduction to Numerical Analysis*, 4 January 2021, §5.1, (5.2)–(5.3),
  and §5.2, Example 5.1. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
* The interior derivative conversion follows Mathlib's
  `taylor_mean_remainder_lagrange_iteratedDeriv`.
-/

public section

open Set

namespace MetaMathlibExt

/-- Let `h ≠ 0` and let `f` be twice continuously differentiable on the closed interval
between `x` and `x + h`. The derivative within that interval at `x` equals the one-sided
difference quotient minus `h / 2` times the ordinary second derivative at some point
strictly between the endpoints. -/
theorem exists_derivWithin_eq_oneSidedDifference_sub_remainder {f : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0)
    (hf : ContDiffOn ℝ 2 f (uIcc x (x + h))) :
    ∃ ξ ∈ uIoo x (x + h), derivWithin f (uIcc x (x + h)) x =
      (f (x + h) - f x) / h - h / 2 * iteratedDeriv 2 f ξ := by
  have hne : x ≠ x + h := fun heq ↦ hh (add_left_cancel (heq.symm.trans (add_zero x).symm))
  have hu : UniqueDiffOn ℝ (uIcc x (x + h)) := uniqueDiffOn_uIcc hne
  have hd : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc x (x + h)))
      (uIcc x (x + h)) :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num) hu
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange (n := 1) hne hf.of_succ (hd.mono Ioo_subset_Icc_self)
  have hderiv : iteratedDerivWithin 2 f (uIcc x (x + h)) ξ = iteratedDeriv 2 f ξ := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu _ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩]
    exact hf.contDiffAt (Icc_mem_nhds_iff.2 hξ)
  rw [hderiv, taylorWithinEval_succ f 0] at hTaylor
  norm_num [taylor_within_zero_eval, iteratedDerivWithin_one, smul_eq_mul, Nat.factorial]
    at hTaylor
  refine ⟨ξ, hξ, eq_sub_iff_add_eq.mpr ((eq_div_iff hh).mpr ?_)⟩
  linear_combination -hTaylor

/-- Let `h ≠ 0` and let `f` be twice continuously differentiable on the closed interval
between `x` and `x + h`. If `f` is also differentiable at `x` in the ambient real line, its
ordinary derivative there equals the one-sided difference quotient minus `h / 2` times the
ordinary second derivative at some point strictly between the endpoints. -/
theorem exists_deriv_eq_oneSidedDifference_sub_remainder {f : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0)
    (hf : ContDiffOn ℝ 2 f (uIcc x (x + h))) (hx : DifferentiableAt ℝ f x) :
    ∃ ξ ∈ uIoo x (x + h), deriv f x =
      (f (x + h) - f x) / h - h / 2 * iteratedDeriv 2 f ξ := by
  have hne : x ≠ x + h := fun heq ↦ hh (add_left_cancel (heq.symm.trans (add_zero x).symm))
  simpa only [hx.derivWithin (uniqueDiffOn_uIcc hne x left_mem_uIcc)] using
    exists_derivWithin_eq_oneSidedDifference_sub_remainder hh hf

/-- Let `h ≠ 0` and let `f` be twice continuously differentiable on the closed interval
between `x` and `x + h`. If the ordinary second derivative has absolute value at most `M`
throughout the open interval, the absolute error of the one-sided difference quotient
relative to the derivative within the closed interval at `x` is at most `|h| / 2 * M`. -/
theorem abs_oneSidedDifference_sub_derivWithin_le {f : ℝ → ℝ} {x h M : ℝ} (hh : h ≠ 0)
    (hf : ContDiffOn ℝ 2 f (uIcc x (x + h)))
    (hM : ∀ ξ ∈ uIoo x (x + h), |iteratedDeriv 2 f ξ| ≤ M) :
    |(f (x + h) - f x) / h - derivWithin f (uIcc x (x + h)) x| ≤ |h| / 2 * M := by
  obtain ⟨ξ, hξ, hDeriv⟩ := exists_derivWithin_eq_oneSidedDifference_sub_remainder hh hf
  rw [hDeriv, sub_sub_cancel, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (hM ξ hξ) (div_nonneg (abs_nonneg h) (by norm_num))

end MetaMathlibExt
