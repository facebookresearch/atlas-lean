/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Polynomial.Lagrange
public import MathlibExt.Analysis.Polynomial.InterpolationError
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

open scoped Polynomial

namespace Lagrange

/-- **Derivative of a Lagrange basis polynomial.** For real nodes `y` and an index `k`, the value
at `t` of the polynomial derivative of the `k`-th Lagrange basis polynomial for these nodes. At
`t = y k` this is `ℓₖ'(y k)` in the Hermite-Lagrange formula. -/
noncomputable def evalBasisDeriv {m : ℕ} (y : Fin m → ℝ) (k : Fin m) (t : ℝ) : ℝ :=
  Polynomial.eval t (Polynomial.derivative (Lagrange.basis Finset.univ y k))

end Lagrange

namespace MathlibExt.Analysis.Numerical

/-- **Hermite interpolant in Lagrange form.** For nodes `y`, a function `f`, derivative values `fp`
at the nodes, and a point `t`, the value
`∑ i, f (y i) * (1 + 2 * ℓᵢ'(y i) * (y i - t)) * ℓᵢ(t)^2 + ∑ i, fp i * (t - y i) * ℓᵢ(t)^2`, where
`ℓᵢ = Lagrange.evalBasis y i`. Levy, *Introduction to Numerical Analysis* (4 January 2021), §3.9.2,
equation (3.50), gives this formula for pairwise distinct nodes with first-derivative data. -/
noncomputable def evalHermiteInterpolant {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (fp : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  (∑ i, f (y i) * (1 + 2 * Lagrange.evalBasisDeriv y i (y i) * (y i - t)) *
    (Lagrange.evalBasis y i t) ^ 2)
  + (∑ i, fp i * (t - y i) * (Lagrange.evalBasis y i t) ^ 2)

/-- **Error of Hermite interpolation.** Let `a < b` and let `f` have `2 * n + 2` continuous
derivatives on `[a, b]`. Given `n + 1` distinct nodes `y` in that interval, there exists a
polynomial `p` of degree at most `2 * n + 1` matching `f` in value and in first derivative at each
node, unique among such degree-bounded polynomials, whose evaluation is the Hermite-Lagrange
formula `evalHermiteInterpolant` built from `Lagrange.evalBasis`. Moreover, for every such
interpolant `q` and each `x ∈ [a, b]`, the error `f x - q.eval x` is the product of the squared
differences `(x - y i) ^ 2` times the `(2 * n + 2)`-nd derivative of `f` at some interior point,
divided by `(2 * n + 2)! `.

The derivative matching uses the polynomial derivative `p.derivative.eval` for `p'` and the
derivative within the interval `derivWithin f (Set.Icc a b)` for `f'`; at an endpoint this is the
one-sided derivative, and inside it agrees with `deriv f`. The ordinary iterated derivative in the
conclusion is appropriate because `ξ` is interior.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics,
University of Maryland, version of 4 January 2021, Section 3.9.2, the Lagrange form (3.50), and
Theorem 3.20 with its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
theorem_wanted exists_hermite_interpolation_error_eq {n : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n + 2 : ℕ) f (Set.Icc a b))
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y) (hyn : ∀ i, y i ∈ Set.Icc a b) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * n + 1 ∧
      (∀ i, p.eval (y i) = f (y i)) ∧
      (∀ i, p.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) ∧
      (∀ t : ℝ, p.eval t = evalHermiteInterpolant y f
        (fun i => derivWithin f (Set.Icc a b) (y i)) t) ∧
      (∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 → (∀ i, q.eval (y i) = f (y i)) →
        (∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) → q = p) ∧
      (∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 → (∀ i, q.eval (y i) = f (y i)) →
        (∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) →
        ∀ x ∈ Set.Icc a b, ∃ ξ ∈ Set.Ioo a b, f x - q.eval x =
          (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
            ∏ i, (x - y i) ^ 2)

end MathlibExt.Analysis.Numerical
