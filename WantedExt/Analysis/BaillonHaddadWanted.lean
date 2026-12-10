/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.Cocoercivity
public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.Analysis.Convex.GradientDescent
public import MathlibExt.Analysis.Convex.GradientDescentStronglyConvex
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# Baillon–Haddad theorem (wanted)

The equivalence between `L`-Lipschitz continuity of the gradient and `1/L`-cocoercivity for a
convex Fréchet-differentiable function on a real Hilbert space, with the descent inequality and
the two-point smooth convex inequality as intermediate equivalent conditions.
-/

@[expose] public section

namespace WantedExt.Analysis.BaillonHaddadWanted

/-- **Baillon–Haddad theorem.** Let `f : E → ℝ` be convex and Fréchet differentiable everywhere on
a real Hilbert space `E`, and let `L > 0`. Then the following four conditions, for all `x, y ∈ E`,
are equivalent:
(1) the gradient is `L`-Lipschitz, `‖∇f(x) - ∇f(y)‖ ≤ L * ‖x - y‖`;
(2) the descent inequality, `f(y) ≤ f(x) + ⟪∇f(x), y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`;
(3) the two-point smooth convex inequality,
`f(x) + ⟪∇f(x), y - x⟫ + (1 / (2 * L)) * ‖∇f(y) - ∇f(x)‖ ^ 2 ≤ f(y)`;
(4) the gradient is `1 / L`-cocoercive,
`(1 / L) * ‖∇f(x) - ∇f(y)‖ ^ 2 ≤ ⟪∇f(x) - ∇f(y), x - y⟫`.
In particular, `L`-Lipschitz continuity of `∇f` holds if and only if `∇f` is `1 / L`-cocoercive.

Sources: J.-B. Baillon and G. Haddad, "Quelques propriétés des opérateurs angle-bornés et
`n`-cycliquement monotones," _Israel Journal of Mathematics_ 26(2):137–150, 1977, Corollaire 10,
doi:10.1007/BF03007664; H. H. Bauschke and P. L. Combettes, _Convex Analysis and Monotone
Operator Theory in Hilbert Spaces_, 2nd ed., Springer, 2017, Theorem 18.15,
doi:10.1007/978-3-319-48311-5. -/
theorem_wanted baillon_haddad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {L : ℝ} (hL : 0 < L) :
    ((∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ↔
      (∀ x y, f y ≤ f x + inner ℝ (gradient f x) (y - x) + L / 2 * ‖y - x‖ ^ 2)) ∧
    ((∀ x y, f y ≤ f x + inner ℝ (gradient f x) (y - x) + L / 2 * ‖y - x‖ ^ 2) ↔
      (∀ x y, f x + inner ℝ (gradient f x) (y - x) +
        1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y)) ∧
    ((∀ x y, f x + inner ℝ (gradient f x) (y - x) +
        1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y) ↔
      (∀ x y, 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y)))

end WantedExt.Analysis.BaillonHaddadWanted
