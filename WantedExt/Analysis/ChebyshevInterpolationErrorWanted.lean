/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Polynomial.InterpolationError
public import MathlibExt.Analysis.Approximation.ChebyshevMinimax
public import Mathlib.Topology.Order.Compact

namespace WantedExt.Analysis.ChebyshevInterpolationErrorWanted

/-- **Interpolation error at the Chebyshev points.** If `f` has `n + 1` continuous
derivatives on `[-1, 1]`, its degree-at-most-`n` Lagrange interpolant at
`x_j = cos ((2j + 1) π / (2n + 2))`, for `0 ≤ j ≤ n`, satisfies
`|f(x) - Q_n(x)| ≤ max_{|ξ| ≤ 1} |f⁽ⁿ⁺¹⁾(ξ)| / (2^n (n + 1)!)`
for every `x ∈ [-1, 1]`, including when `n = 0`.

Derivatives are taken within the closed interval, so their endpoint values are
one-sided. The maximum is expressed as the supremum of the image of the absolute
value of `iteratedDerivWithin`; continuous differentiability on the compact,
nonempty interval ensures that this supremum is attained.

Source: D. Levy, *Introduction to Numerical Analysis*, University of Maryland,
version of 4 January 2021, §3.8, Theorems 3.12–3.13 and equation (3.38),
<https://www.math.umd.edu/~dlevy/resources/notes.pdf>. -/
public theorem_wanted abs_sub_evalInterpolant_chebyshev_le {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc (-1 : ℝ) 1)) :
    let nodes : Fin (n + 1) → ℝ := fun j =>
      Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 2))
    let M : ℝ := sSup ((fun ξ : ℝ =>
      |iteratedDerivWithin (n + 1) f (Set.Icc (-1 : ℝ) 1) ξ|) '' Set.Icc (-1 : ℝ) 1)
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - Lagrange.evalInterpolant nodes f x| ≤
        M / ((2 : ℝ) ^ n * ((n + 1).factorial : ℝ))

end WantedExt.Analysis.ChebyshevInterpolationErrorWanted
