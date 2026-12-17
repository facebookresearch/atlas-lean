/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlternatingSeriesContinuedFraction
public import Mathlib.Data.EReal.Operations
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Algebraic.Basic
import MathlibExt.NumberTheory.ThreeStepPatternApproximation
import MathlibExt.NumberTheory.IrrationalityExponentOfRatApproximation

/-!
# Irrationality exponent of the three-step continued fraction

If $\beta \ge 1$ and all the $\omega_n$ are positive integers, the three-step alternating
series has irrationality exponent at least $2 + \beta + L$, where $L$ is the extended-real
limit superior of $\log(\omega_n)/\log(q_{3n})$. Its sum is transcendental.

## References

* Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with Predictable
  Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.4,
  pp. 1–11, Theorem 9. We use the convergent error bound directly instead of the formula for
  the irrationality exponent cited in the paper.
* K. F. Roth, *Rational approximation to algebraic numbers*, Mathematika 2 (1955), pp. 1–20
  (Theorem 1 of Ayadi–Ben Bechir–Saadaoui).
-/

namespace MetaMathlibExt

open Filter

/-- **Irrationality exponent of the three-step pattern.** Let $\beta \ge 1$ be a natural number,
let $(\omega_n)_{n \ge 0}$ be positive integers, let $(q_n)_{n \ge 0}$ be the convergent
denominators of the three-step pattern for $\beta$ and $(\omega_n)$, and let
$x = \sum_{i \ge 0} (-1)^i / (q_i q_{i+1})$. Let $L$ be the limit superior, in the extended real
numbers, of $\ln \omega_n / \ln q_{3n}$ as $n \to \infty$. Then $x$ is Liouville with exponent $p$
for every real $p < 2 + \beta + L$, that is, for each such $p$ there is a constant $C$ such that
$0 < |x - m/k| < C / k^p$ for infinitely many positive integers $k$, each with some integer $m$.
Moreover $2 + \beta \le 2 + \beta + L$, and $x$ is transcendental.

In other words, the irrationality exponent of $x$ satisfies $\mu(x) \ge 2 + \beta + L$, where $L$
may be $+\infty$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Theorem 9. -/
public theorem threeStepPattern_irrationalityExponent (β : ℕ) (hβ : 1 ≤ β) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) :
    let q := threeStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    let L : EReal := Filter.limsup (fun n : ℕ =>
      ((Real.log (ω n) / Real.log (q (3 * n)) : ℝ) : EReal)) Filter.atTop
    (∀ p : ℝ, (p : EReal) < 2 + β + L → LiouvilleWith p x) ∧
      (2 + β : EReal) ≤ 2 + β + L ∧ Transcendental ℤ x := by
  intro q x L
  exact irrationalityExponent_of_exists_rat_approximation β hβ 3 (by norm_num) ω q hω x
    (threeStepPattern_exists_rat_approximation β ω hω)

end MetaMathlibExt
