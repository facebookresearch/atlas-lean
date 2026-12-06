/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.Polynomial.Lagrange

@[expose] public section

namespace MathlibExt.Analysis.PolynomialInterpolationErrorWanted

/-- **Error of polynomial interpolation.** Let `a < b` and let `f` have `n + 1` continuous
derivatives on `[a, b]`. For `n + 1` distinct nodes `y` in `[a, b]`, let `Q_n` be the
polynomial of degree at most `n` interpolating `f` at these nodes, evaluated by
`Lagrange.evalInterpolant y f`. For every `x ∈ [a, b]`, there is `ξ ∈ (a, b)` such that
`f(x) - Q_n(x) = f⁽ⁿ⁺¹⁾(ξ) / (n + 1)! * ∏ᵢ (x - yᵢ)`.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of
Mathematics, University of Maryland, version of 4 January 2021, §3.7, Theorem 3.9 and its
proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem_wanted exists_lagrange_interpolation_error_eq {n : ℕ} {a b : ℝ}
    (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc a b))
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y)
    (hyn : ∀ i, y i ∈ Set.Icc a b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b, f x - Lagrange.evalInterpolant y f x =
      (iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ)) *
        ∏ i : Fin (n + 1), (x - y i)

end MathlibExt.Analysis.PolynomialInterpolationErrorWanted
