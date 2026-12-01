/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Generalizations of several explicit formulas for Euler polynomials

Statements from Nouara Mokhtari, Rachid Boumahdi, and
Farid Bencherif, "Generalizations of Several Explicit
Formulas for Euler Polynomials", *INTEGERS* 25 (2025),
Article A65
(<https://math.colgate.edu/~integers/vol25.html>).

The Euler polynomial `E_n(x)` is `eulerPoly n`, defined
through Bernoulli polynomials by
`E_n(x) = (2 / (n + 1)) (B_{n+1}(x) - 2^{n+1} B_{n+1}(x / 2))`.
The paper's generalized Stirling polynomial
`S(n, k, x) = (1 / k!) ∑_j (k choose j) (-1)^{k-j} (x + j)^n`
(Proposition 3.1) is `genStirlingPoly n k`. The
coefficients `α_k` of the paper's Lemma 2.2, the Taylor
coefficients of `(2 + 2z) / (2 + 2z + z^2)`, are
`eulerAlpha`, defined by the recurrence that generating
function imposes. The order-`α` Euler polynomials
`E_n^{(α)}(x)` (with generating function
`(2 / (e^t + 1))^α e^{xt}`) are `eulerPolyGen`, built
from the numbers `eulerNumGen α k = E_k^{(α)}(0)`, which
are defined by the coefficient recurrence of that
generating function's logarithmic derivative; both are
defined in
`MathlibExt.NumberTheory.EulerPolynomialFormulasEulerPolyGenRecurrence`. All
formulas below were pinned and verified by exact rational
computation (the extraction of this paper flattens most
displays; the ranges and coefficients stated here are the
unique readings consistent with the surviving fragments).

Lemmas 2.1, 2.3 and 2.4 use the composition operator
`S(D) = ∑_k s_k D^k` of a formal power series `S`, acting on
polynomials (`powerSeriesOp`); Lemma 2.2's closed form for
`α_k` and Theorem 4.4 were read from the journal PDF.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.EulerPolynomialBinomialAverage
public import MathlibExt.NumberTheory.EulerPolynomialStirling
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.EulerPolynomialFormulasEulerPolyGenRecurrence
public import MathlibExt.NumberTheory.EulerPolynomialFormulasEulerPolyHalfEqSum
public import MathlibExt.NumberTheory.EulerPolynomialGeneralizedStirling
public import MathlibExt.NumberTheory.EulerPolynomialFormulasDoubleSum
public import MathlibExt.NumberTheory.EulerPolynomialFormulasAppell

set_option autoImplicit false

@[expose] public section

open Polynomial

namespace MathlibExt.NumberTheory.EulerPolynomialFormulasWanted

/-- **Lemma 2.3** (corrected reading): with
`S(z) = 2e^z / (1 + e^{2z}) = e^z S_E(2z)`,
`2ⁿ E_n((x + 1)/2) = S(D)(xⁿ)`, and with `Δ = e^z - 1`,
`S = (2 + 2Δ)/(2 + 2Δ + Δ²) = ∑_k α_k Δ^k`. The paper prints
the denominator as `2 + e^{2D}`, which contradicts its own
`e^D S_E(2D)` and `2 + 2Δ + Δ²` (constant terms `2/3` versus
`1`); `1 + e^{2D}` is used.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Lemma 2.3. -/
theorem_wanted eulerPoly_half_appell :
    let S : PowerSeries ℚ := (2 * PowerSeries.exp ℚ) *
      (1 + PowerSeries.exp ℚ ^ 2)⁻¹
    let Δ : PowerSeries ℚ := PowerSeries.exp ℚ - 1
    (∀ n : ℕ, (2 : ℚ) ^ n • (eulerPoly n).comp (C (1 / 2) * (X + 1)) =
        powerSeriesOp S (X ^ n)) ∧
      S * (2 + 2 * Δ + Δ ^ 2) = 2 + 2 * Δ ∧
      S = (PowerSeries.mk eulerAlpha).subst Δ

/-- **Lemma 2.4**: `S(D) M_x - M_x S(D) = S'(D)` on
polynomials, `M_x` being multiplication by `x`.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Lemma 2.4. -/
theorem_wanted powerSeriesOp_mul_X_sub {R : Type*} [CommRing R]
    (S : PowerSeries R) (p : R[X]) :
    powerSeriesOp S (X * p) - X * powerSeriesOp S p =
      powerSeriesOp (PowerSeries.derivative S) p

/-- **Theorem 4.4**: for every complex `α` and
`m ≥ ⌊n/2⌋`, `E_n^{(α)}(x) = ∑_{k=0}^m ((-1)^k / 2^{n+k})
(α + k - 1 choose k) ∑_{j=0}^{2k} (-1)^j (2k choose j)
(2x - α - k + j)ⁿ`, with
`(α + k - 1 choose k) = α(α + 1)⋯(α + k - 1)/k!`.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Theorem 4.4. -/
theorem_wanted eulerPolyGen_eq_sum (α : ℂ) (n m : ℕ)
    (hm : n / 2 ≤ m) :
    eulerPolyGen α n =
      ∑ k ∈ Finset.range (m + 1),
        C ((-1) ^ k / (2 : ℂ) ^ (n + k) *
            ((ascPochhammer ℂ k).eval α / (Nat.factorial k : ℂ))) *
          ∑ j ∈ Finset.range (2 * k + 1),
            C ((-1) ^ j * (Nat.choose (2 * k) j : ℂ)) *
              (C 2 * X + C ((j : ℂ) - α - k)) ^ n

end MathlibExt.NumberTheory.EulerPolynomialFormulasWanted
