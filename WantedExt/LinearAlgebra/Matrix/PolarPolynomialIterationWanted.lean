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

See Amsel, Persson, Musco and Gower, *The Polar Express*, arXiv:2505.16932v5, §1.2 and equations
(2)–(6), §3.4–3.5 and Appendix E; Bernstein and Newhouse, *Old Optimizer, New Norm*,
arXiv:2409.20325v2, Appendix A, equations (36)–(37).
-/

namespace Matrix

open Filter Function Polynomial Set
open scoped Topology

variable {m n r : ℕ}

/-- Composition of two odd actions. The displayed coefficient polynomial represents
$p\circ p'$ when $p(x)=xq(x^2)$ and $p'(x)=xs(x^2)$. -/
public theorem_wanted oddPolarPolynomialEval_comp (q s : Polynomial ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    oddPolarPolynomialEval (s * q.comp (Polynomial.X * s ^ 2)) X =
      oddPolarPolynomialEval q (oddPolarPolynomialEval s X)

/-- Cubic convergence from a compact SVD with every positive singular value in $(0,\sqrt 3)$.
This is a sufficient basin. The rank-zero case is included by allowing `r = 0`. -/
public theorem_wanted tendsto_polarNewtonSchulz_iterate_of_compact_svd
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, s i ∈ Ioo 0 (Real.sqrt 3)) :
    Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 X.polarFactor)

open scoped Matrix.Norms.Frobenius in
/-- Frobenius normalization makes every positive singular value at most one, preserves the
canonical factor, and starts a convergent cubic iteration. -/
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
/-- On matrices whose full thin singular-value list lies in a positive compact interval, the
largest spectral error is the largest scalar error on that interval, and both are attained. -/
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

/-- The classical quintic converges from positive singular values in $(0,1]$. -/
public theorem_wanted tendsto_polarClassicalQuintic_iterate (X : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal s * Vᵀ)
    (hs : ∀ i, s i ∈ Ioc 0 1) :
    Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k] X) atTop
      (𝓝 X.polarFactor)

/-- For the printed Jordan coefficients, $p(1)=0.701$. Its exact iteration does not converge to
the polar factor of any nonzero real rectangular input. This is not a claim about Muon training. -/
public theorem_wanted polarPrintedJordanQuintic_iterate_not_tendsto_polarFactor
    (X : Matrix (Fin m) (Fin n) ℝ) (hX : X ≠ 0) :
    ¬ Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarPrintedJordanQuintic)^[k] X) atTop
      (𝓝 X.polarFactor)

/-- The positive cubic basin is not necessary. There is a positive initial value above
$\sqrt 3$ that reaches one in exactly two scalar updates, whereas $9/5$ tends to $-1$. -/
public theorem_wanted polarNewtonSchulzScalar_outside_basin :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ))

end Matrix
