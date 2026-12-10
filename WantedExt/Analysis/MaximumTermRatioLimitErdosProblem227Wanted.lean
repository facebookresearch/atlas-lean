/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Maximum term versus maximum modulus (Erdős Problem 227)

Erdős Problem 227: let `f = ∑_{n ≥ 0} a_n zⁿ` be an entire function that is not a polynomial. If
`lim_{r → ∞} max_n |a_n rⁿ| / max_{|z| = r} |f(z)|` exists, must it be `0`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace MathlibExt.Analysis.MaximumTermRatioLimitErdosProblem227Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #227, https://www.erdosproblems.com/227 (status
DISPROVED). UnsolvedMath record UM-30006779 (`EP-227`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

An entire function is a power series converging on `ℂ`, and not a polynomial means infinitely many
nonzero coefficients. The maximum term `μ(r)` and the maximum modulus `M(r)` are real suprema,
defined for arbitrary coefficients and every real `r`; when the series converges on `ℂ` and
`r ≥ 0` both are attained, so they are the classical maxima.
-/

open Filter Topology

/-- The real supremum `μ(r) = sup_n |a_n| r^n`, for arbitrary coefficients `a` and real `r`: `0`
when the family is not bounded above, and not attained in general (for `r = 1` and
`a_n = 1 - 1/(n+2)` it is `1`, which no term equals). When the power series `∑ a_n z^n` converges
on `ℂ` and `r ≥ 0`, the terms are nonnegative and tend to `0`, so the supremum is attained and is
the maximum term `max_n |a_n| r^n`. -/
noncomputable def maxTerm (a : ℕ → ℂ) (r : ℝ) : ℝ :=
  ⨆ n : ℕ, ‖a n‖ * r ^ n

/-- The real supremum `M(r) = sup_{|z| = r} |∑' n, a_n z^n|` over the circle of radius `r`, where
the unconditional sum is `0` where the series does not converge and the supremum of an empty family
or of one not bounded above is `0`; in particular `M(r) = 0` for `r < 0`. When the series
converges on `ℂ` (`f(z) = ∑ a_n z^n` entire) and `r ≥ 0`, `|f|` is continuous on the compact
circle, so the supremum is attained and is the maximum modulus `max_{|z| = r} |f(z)|`. -/
noncomputable def maxModulus (a : ℕ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : Metric.sphere (0 : ℂ) r, ‖∑' n : ℕ, a n * (z : ℂ) ^ n‖

/-- Erdős Problem 227: for every entire `f(z) = ∑ a_n z^n` that is not a polynomial (the series
converges everywhere and infinitely many `a_n ≠ 0`), if `μ(r) / M(r)` has a limit as `r → ∞`, the
limit is `0`. -/
def maximumTermRatioLimitIsZero : Prop :=
  ∀ a : ℕ → ℂ, (∀ z : ℂ, Summable (fun n => a n * z ^ n)) → {n | a n ≠ 0}.Infinite →
    ∀ L : ℝ, Tendsto (fun r => maxTerm a r / maxModulus a r) atTop (𝓝 L) → L = 0

/--
**Negation of Erdős Problem 227 on maximum term and maximum modulus, as a statement.**
This is the statement that some entire function $f(z) = \sum a_n z^n$ that is not a polynomial has
$\mu(r)/M(r)$ converging, as $r \to \infty$, to a limit other than $0$, where
$\mu(r) = \max_n |a_n| r^n$ is the maximum term and $M(r) = \max_{|z| = r} |f(z)|$ the maximum
modulus.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #227: "Let $f=\sum_{n=0}^\infty a_nz^n$ be an
entire function which is not a polynomial. Is it true that if
$\lim_{r\to \infty} \frac{\max_n\lvert a_nr^n\rvert}{\max_{\lvert z\rvert=r}\lvert f(z)\rvert}$
exists then it must be $0$?" "Clunie (unpublished) proved this if $a_n\geq 0$ for all $n$. This was
disproved in general by Clunie and Hayman [ClHa64], who showed that the limit can take any value in
$[0,1/2]$."

Source: J. Clunie and W. K. Hayman, The maximum term of a power series, J. Analyse Math. 12 (1964),
143–186, as reported in T. F. Bloom, *Erdős Problems*, Problem #227, resolution paragraph following
the displayed quotient, <https://www.erdosproblems.com/latex/227>.
-/
public theorem_wanted maximumTermRatioLimitIsZero_refuted : ¬ maximumTermRatioLimitIsZero

end MathlibExt.Analysis.MaximumTermRatioLimitErdosProblem227Wanted
