/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Analysis.Numerical.RichardsonDifference

@[expose] public section

namespace MathlibExt.Analysis.RichardsonCenteredDifferenceWanted

/-!
# Richardson extrapolation of the centered difference quotient (wanted)

For `h₀ > 0`, on `[x - 2*h₀, x + 2*h₀]`, the first extrapolation has the displayed stencil and a
fourth-order error bound for `0 < h ≤ h₀` under `C⁵`; under `C⁷` the second has a sixth-order error
bound for `0 < h ≤ h₀/2`.
-/

/-- **Richardson extrapolation of the centered difference quotient.** Let `f`
be five times continuously differentiable on `[x - 2 * h₀, x + 2 * h₀]` with
`0 < h₀`. Then there is a constant `C` such that for `0 < h ≤ h₀`,
`|f'(x) - (4 * D(h) - D(2 * h)) / 3| ≤ C * h ^ 4`, and the combination equals
the five-point stencil
`(-f (x + 2 * h) + 8 * f (x + h) - 8 * f (x - h) + f (x - 2 * h)) / (12 * h)`.
Moreover, if `f` is seven times continuously differentiable on the same
interval, then `(16 * S(h) - S(2 * h)) / 15` approximates `f'(x)` with error
`O(h ^ 6)` for `0 < h ≤ h₀ / 2`.

Source for the stencils and approximation orders: Doron Levy, *Introduction to Numerical Analysis*, University of Maryland, 4 January 2021, §5.4, (5.18)–(5.23) and the unnumbered formula immediately after (5.23), https://www.math.umd.edu/~dlevy/resources/notes.pdf. The positive mesh bound and finite-smoothness, closed-interval estimates are the formulation used here. -/
public theorem_wanted richardson_extrapolation_centered_difference
    {f : ℝ → ℝ} {x h₀ : ℝ} (hh₀ : 0 < h₀)
    (hf : ContDiffOn ℝ 5 f (Set.Icc (x - 2 * h₀) (x + 2 * h₀))) :
    (∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      |deriv f x - MetaMathlibExt.richardsonDifference f x h| ≤ C * h ^ 4) ∧
    (∀ h : ℝ, 0 < h → h ≤ h₀ →
      MetaMathlibExt.richardsonDifference f x h =
        (-f (x + 2 * h) + 8 * f (x + h) - 8 * f (x - h) + f (x - 2 * h)) /
          (12 * h)) ∧
    (ContDiffOn ℝ 7 f (Set.Icc (x - 2 * h₀) (x + 2 * h₀)) →
      ∃ C₂ : ℝ, ∀ h : ℝ, 0 < h → h ≤ h₀ / 2 →
        |deriv f x - (16 * MetaMathlibExt.richardsonDifference f x h -
          MetaMathlibExt.richardsonDifference f x (2 * h)) / 15| ≤ C₂ * h ^ 6)

end MathlibExt.Analysis.RichardsonCenteredDifferenceWanted
