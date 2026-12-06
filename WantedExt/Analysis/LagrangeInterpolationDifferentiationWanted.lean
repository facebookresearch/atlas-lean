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

/-! # Differentiation of the Lagrange interpolant at its nodes -/

@[expose] public section

namespace MathlibExt.Analysis.LagrangeInterpolationDifferentiationWanted

/-- **Differentiation of the interpolating polynomial.** For `n ≥ 1`, distinct real nodes
`x₀, …, xₙ`, their smallest enclosing closed interval `[a, b]`, and a function `f` that is
`C^(n + 1)` on this interval, each node `xₖ` admits a remainder point `ξ ∈ (a, b)` such that
`f'(xₖ) = ∑ⱼ f(xⱼ) lⱼ'(xₖ) + f^(n + 1)(ξ) / (n + 1)! * ∏ⱼ≠ₖ (xₖ - xⱼ)`.
Here `lⱼ = Lagrange.evalBasis x j`, and the sum equals the derivative of the degree-at-most-`n`
interpolant `Qₙ = Lagrange.evalInterpolant x f`. The endpoints are attained by nodes, so
`[a, b]` is precisely their closed interval hull. Derivatives of `f` are taken within `[a, b]`,
giving the one-sided interpretation at endpoint nodes and ordinary derivatives in the interior.

Source: ATLAS, "Differentiation of the interpolating polynomial",
https://github.com/facebookresearch/atlas-lean; D. Levy, *Introduction to Numerical Analysis*,
4 January 2021, §3.7, Theorem 3.9, and §5.2, formulas (5.7)–(5.10),
https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
public theorem_wanted derivWithin_eq_lagrange_sum_add_remainder
    (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (a b : ℝ) (hmem : ∀ j, x j ∈ Set.Icc a b)
    (ha : ∃ j, x j = a) (hb : ∃ j, x j = b)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (n + 1) f (Set.Icc a b)) :
    ∀ k : Fin (n + 1), ∃ ξ ∈ Set.Ioo a b,
      derivWithin f (Set.Icc a b) (x k) =
        (∑ j : Fin (n + 1), f (x j) * deriv (Lagrange.evalBasis x j) (x k)) +
          iteratedDerivWithin (n + 1) f (Set.Icc a b) ξ / (Nat.factorial (n + 1) : ℝ) *
            ∏ j ∈ Finset.univ.erase k, (x k - x j) ∧
      deriv (Lagrange.evalInterpolant x f) (x k) =
        ∑ j : Fin (n + 1), f (x j) * deriv (Lagrange.evalBasis x j) (x k)

end MathlibExt.Analysis.LagrangeInterpolationDifferentiationWanted
