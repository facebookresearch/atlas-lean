/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.MonotoneGradient
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add

open MathlibExt.Analysis.Convex

-- The square norm is convex on each open Euclidean ball, including in dimension zero.
-- The certificate is twice the square norm of the displacement, not a coordinatewise order.
example {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ConvexOn ℝ (Metric.ball c r) (fun x ↦ ‖x‖ ^ 2) := by
  apply (convexOn_iff_monotone_gradient Metric.isOpen_ball (convex_ball c r)
    (fun x _ ↦ (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt.differentiableWithinAt)).2
  intro x _ y _
  simp only [inner_sub_left, inner_gradient_left, fderiv_norm_sq_apply, two_nsmul,
    add_apply, innerSL_apply_apply]
  have h := real_inner_self_nonneg (x := x - y)
  rw [inner_sub_left] at h
  linarith

-- The forward implication detects nonconvexity at two interior points of a proper open interval.
example : ¬ ConvexOn ℝ (Set.Ioo (-2 : ℝ) 2) (fun x ↦ -(x ^ 2)) := by
  intro h
  have hm := (convexOn_iff_monotone_gradient (f := fun x : ℝ ↦ -(x ^ 2)) isOpen_Ioo
    (convex_Ioo _ _) ((differentiable_id.pow 2).neg.differentiableOn)).1 h
  have hpair := hm 1 (by norm_num) 0 (by norm_num)
  have hg (x : ℝ) : gradient (fun t : ℝ ↦ -(t ^ 2)) x = -(2 * x) := by
    simpa [Pi.neg_def] using ((hasDerivAt_pow 2 x).neg.hasGradientAt').gradient
  norm_num [hg, Real.inner_apply] at hpair

-- The function need not be differentiable off the set: absolute value has constant gradient
-- on the open positive half-line even though it is not differentiable at its boundary.
example : ConvexOn ℝ (Set.Ioi (0 : ℝ)) abs := by
  have hd (x : ℝ) (hx : 0 < x) := (hasDerivAt_abs_pos hx).hasGradientAt'
  apply (convexOn_iff_monotone_gradient isOpen_Ioi (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)).2
  intro x hx y hy
  simp [(hd x hx).gradient, (hd y hy).gradient]
