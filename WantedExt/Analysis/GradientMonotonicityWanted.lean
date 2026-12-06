/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Convex.FirstOrderCondition

namespace MathlibExt.Analysis.Convex.FirstOrderCondition

/-- On an open convex subset of `ℝⁿ`, a differentiable real-valued function is convex if and
only if its gradient is monotone: the inner product of the gradient difference with the
point difference is nonnegative for every pair of points in the set.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, Exercise 3.11. -/
theorem_wanted convexOn_iff_forall_inner_gradient_sub_nonneg
    {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hso : IsOpen s) (hs : Convex ℝ s) (hf : DifferentiableOn ℝ f s) :
    ConvexOn ℝ s f ↔
      ∀ x ∈ s, ∀ y ∈ s, 0 ≤ inner ℝ (gradient f x - gradient f y) (x - y)

end MathlibExt.Analysis.Convex.FirstOrderCondition
