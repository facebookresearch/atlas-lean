/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration

/-!
# Singular-value calculus and convergence of odd polar iterations

The statements use exact arithmetic. A thin factorization uses orthonormal columns on both sides;
its diagonal may be signed when the statement concerns polynomial calculus, and strictly positive
when it describes the compact singular value decomposition of a nonzero matrix. The canonical
polar factor is `Matrix.polarFactor`.

See Amsel, Persson, Musco and Gower, *The Polar Express*, arXiv:2505.16932v5, §2 for the Gram-power
formula and the reduction to singular values, §1.2 for the printed Jordan coefficients, and
equations (3)–(6) and Appendix E for the worst-case spectral reduction. See Bernstein and
Newhouse, *Old Optimizer, New Norm*, arXiv:2409.20325v2, Appendix A, equations (36)–(37), for
Newton–Schulz and its convergence interval. The outside-basin and nonconvergence examples
below are deductions from the scalar formulas, not statements quoted from either source.
-/

namespace Matrix

open Filter Function Polynomial Set
open scoped Topology

variable {m n r : ℕ}

/-- If $p(x)=xq(x^2)$ and $p'(x)=xs(x^2)$, their composition $p\circ p'$ has coefficient
polynomial $s(y)q(ys(y)^2)$. The same composition identity holds for the rectangular matrix
actions. This follows algebraically from the Gram-power formula in *The Polar Express*,
arXiv:2505.16932v5, §2. -/
public theorem_wanted oddPolarPolynomialEval_comp (q s : Polynomial ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    oddPolarPolynomialEval (s * q.comp (Polynomial.X * s ^ 2)) X =
      oddPolarPolynomialEval q (oddPolarPolynomialEval s X)

/-- Convergence of the cubic Newton–Schulz iteration from a compact SVD with every positive
singular value in $(0,\sqrt 3)$. This is a sufficient basin, not a claim of third-order convergence.
The rank-zero case is included by allowing `r = 0`.
See Bernstein–Newhouse, arXiv:2409.20325v2, Appendix A, equations (36)–(37), for the cubic
iteration and its convergence interval. Here the positive basin is applied to a compact SVD. -/
public theorem_wanted tendsto_polarNewtonSchulz_iterate_of_compact_svd
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, s i ∈ Ioo 0 (Real.sqrt 3)) :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 X.polarFactor)

open scoped Matrix.Norms.Frobenius in
/-- Dividing a nonzero matrix by its Frobenius norm puts every positive singular value in
$(0,1]$ and preserves its canonical polar factor. The cubic Newton–Schulz iteration started
from this normalized matrix converges to the original canonical factor. This follows from
the singular-value reduction in *The Polar Express*, arXiv:2505.16932v5, §2, together with
the Frobenius bound on each singular value. -/
public theorem_wanted polarNewtonSchulz_normalized (G : Matrix (Fin m) (Fin n) ℝ) (hG₀ : G ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hG : G = U * diagonal s * Vᵀ)
    (hs : ∀ i, 0 < s i) :
    let X : Matrix (Fin m) (Fin n) ℝ := ‖G‖⁻¹ • G
    (∀ i, s i / ‖G‖ ∈ Ioc 0 1) ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor)

/-- The canonical polar factor of the zero matrix is zero. -/
public theorem_wanted polarFactor_zero : (0 : Matrix (Fin m) (Fin n) ℝ).polarFactor = 0

open scoped Matrix.Norms.L2Operator in
/-- For real rectangular matrices whose full thin singular-value list lies in a positive compact
interval $[l,u]$, the maximum spectral error of the odd matrix action is
$\max_{x\in[l,u]}|1-xq(x^2)|$, and both maxima are attained. See *The Polar Express*,
arXiv:2505.16932v5, equations (3)–(6) and Appendix E, for the worst-case reduction. Attainment
here allows a rectangular diagonal matrix with a maximizing singular value. -/
public theorem_wanted oddPolarPolynomialEval_worst_case (q : Polynomial ℝ)
    (hm : 0 < m) (hn : 0 < n) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    let admissible : Set (Matrix (Fin m) (Fin n) ℝ) := {X |
      ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ)
        (s : Fin (min m n) → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        X = U * diagonal s * Vᵀ ∧ ∀ i, s i ∈ Icc l u}
    ∃ e : ℝ, IsGreatest ((fun X => ‖X.polarFactor - oddPolarPolynomialEval q X‖) '' admissible) e ∧
      IsGreatest ((fun x => |1 - oddPolarScalarEval q x|) '' Icc l u) e

open scoped Matrix.Norms.L2Operator in
/-- On a positive-rank compact SVD, the spectral error after finitely many odd steps is the
largest of the scalar errors. The diagonal iterate itself is given by
`oddPolarPolynomialEval_iterate_factorization`, which also applies to signed diagonal data. -/
public theorem_wanted oddPolarPolynomialEval_iterate_error (q : Polynomial ℝ) (k : ℕ)
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, 0 < s i) (hr : 0 < r) :
    let Y := (oddPolarPolynomialEval q)^[k] X
    let sₖ := fun i => (oddPolarScalarEval q)^[k] (s i)
    IsGreatest (range fun i => |1 - sₖ i|) ‖X.polarFactor - Y‖

/-- With $p(x)=(15x-10x^3+3x^5)/8$, iterating the classical quintic on a compact SVD with
positive singular values in $(0,1]$ converges to the canonical polar factor. This is the
classical choice discussed in the polar-iteration task card. The monotone convergence on
$(0,1]$ follows from $p(x)-x=x(1-x^2)(7-3x^2)/8$ and $p'(x)=15(1-x^2)^2/8$. -/
public theorem_wanted tendsto_polarClassicalQuintic_iterate (X : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal s * Vᵀ)
    (hs : ∀ i, s i ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k] X) atTop
      (𝓝 X.polarFactor)

/-- For the Jordan coefficients printed in *The Polar Express*, arXiv:2505.16932v5, §1.2,
$p(1)=701/1000$. Hence the canonical polar factor of a nonzero real rectangular input is not
fixed by the matrix update and cannot be the limit of its exact iteration. This is a deduction
from the coefficient values and continuity, not a claim about Muon training. -/
public theorem_wanted polarPrintedJordanQuintic_iterate_not_tendsto_polarFactor
    (X : Matrix (Fin m) (Fin n) ℝ) (hX : X ≠ 0) :
    ¬ Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarPrintedJordanQuintic)^[k] X) atTop
      (𝓝 X.polarFactor)

/-- The interval $(0,\sqrt 3)$ is sufficient, not necessary, for the scalar cubic iteration
to converge to $1$. An initial $x>\sqrt 3$ with $x^3-3x-4=0$ maps to $-2$ and then to $1$.
In contrast, $9/5$ maps to $-27/125$ and converges to $-1$, by oddness and the positive basin.
Both examples follow from the scalar Newton–Schulz formula. -/
public theorem_wanted polarNewtonSchulzScalar_outside_basin :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ))

end Matrix
