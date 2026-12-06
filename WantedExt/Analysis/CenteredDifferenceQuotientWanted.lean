/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.Order.IntermediateValue

/-! # Error of the centered difference quotient -/

namespace WantedExt.Analysis.CenteredDifferenceQuotientWanted

/-- If `h > 0` and `f` is three times continuously differentiable on `[x - h, x + h]`,
there is `ξ ∈ (x - h, x + h)` such that
`f'(x) = (f(x + h) - f(x - h)) / (2 * h) - (h ^ 2 / 6) * f'''(ξ)`.
The exact remainder has the factor `h ^ 2`, giving a second-order approximation.
Smoothness on the closed interval is expressed by `ContDiffOn`; both derivative
evaluations are at interior points, where the ordinary derivatives apply.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, Section 5.1,
formulas (5.4)–(5.5) and the Taylor expansion argument with the intermediate value
theorem before (5.5); Section 5.2, Example 5.3,
https://www.math.umd.edu/~dlevy/resources/notes.pdf.
The prerequisites are Mathlib's `taylor_mean_remainder_lagrange` and
`intermediate_value_Icc`. -/
public theorem_wanted exists_centered_difference_quotient_error
    (f : ℝ → ℝ) (x h : ℝ) (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x - h) (x + h))) :
    ∃ ξ ∈ Set.Ioo (x - h) (x + h),
      deriv f x = (f (x + h) - f (x - h)) / (2 * h) -
        (h ^ 2 / 6) * iteratedDeriv 3 f ξ

end WantedExt.Analysis.CenteredDifferenceQuotientWanted
