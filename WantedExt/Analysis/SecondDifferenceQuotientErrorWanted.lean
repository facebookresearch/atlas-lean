/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace MetaMathlibExt

/-- **Error of the second difference quotient.** If `h > 0` and `f` is four times
continuously differentiable on `[x - h, x + h]`, there is `ξ ∈ (x - h, x + h)` such that
`(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 =
  iteratedDeriv 2 f x + (h ^ 2 / 12) * iteratedDeriv 4 f ξ`.
The factor `h ^ 2 / 12` gives the second-order truncation error.

Source: D. Levy, *Introduction to Numerical Analysis*, Department of Mathematics,
University of Maryland, version of 4 January 2021, Section 5.1, formula (5.6) and the
Taylor expansion argument following it, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem_wanted second_difference_quotient_error (f : ℝ → ℝ) (x h : ℝ)
    (hh : 0 < h) (hf : ContDiffOn ℝ 4 f (Set.Icc (x - h) (x + h))) :
    ∃ ξ ∈ Set.Ioo (x - h) (x + h),
      (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 =
        iteratedDeriv 2 f x + (h ^ 2 / 12) * iteratedDeriv 4 f ξ

end MetaMathlibExt
