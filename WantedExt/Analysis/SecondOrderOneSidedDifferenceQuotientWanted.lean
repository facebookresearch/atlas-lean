/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import MathlibExt.Analysis.Polynomial.Lagrange

@[expose] public section

namespace Lagrange

/-- **Second-order one-sided difference quotient.** If `h > 0` and `f` is three times
continuously differentiable on `[x, x + 2 * h]`, the derivative at `x` of its quadratic
Lagrange interpolant on the nodes `x`, `x + h`, `x + 2 * h` is
`(-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h)`. There is a point
`ξ ∈ (x, x + 2 * h)` where the right derivative of `f` at `x` equals this quotient plus
`(h ^ 2 / 3) * iteratedDeriv 3 f ξ`.

The endpoint derivative is taken within the closed interval, since smoothness is assumed
only there; the third derivative at the interior point is the ordinary iterated derivative.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 5.2, Example 5.2,
formula (5.12), with nodes `x`, `x + h`, `x + 2 * h`,
https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
theorem_wanted second_order_one_sided_difference_quotient (f : ℝ → ℝ) (x h : ℝ)
    (hh : 0 < h) (hf : ContDiffOn ℝ 3 f (Set.Icc x (x + 2 * h))) :
    deriv (Lagrange.evalInterpolant (fun i : Fin 3 => x + (i : ℝ) * h) f) x =
        (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h) ∧
      ∃ ξ ∈ Set.Ioo x (x + 2 * h),
        derivWithin f (Set.Icc x (x + 2 * h)) x =
          (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h) +
            (h ^ 2 / 3) * iteratedDeriv 3 f ξ

end Lagrange
