/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

@[expose] public section

namespace MathlibExt.Analysis.HarmonicPolynomialGrowthWanted

/-- **Harmonic functions of polynomial growth on $\mathbb{R}^n$ are polynomials.**
Let $n \ge 1$ and let $u : \mathbb{R}^n \to \mathbb{R}$ be $C^2$ and harmonic everywhere. If
$N$ is a nonnegative real number and a fixed real constant $C$ satisfies
$|u(x)| \le C\,(1 + \|x\|^N)$ for every $x$, then $u$ is represented everywhere by a real
multivariate polynomial of total degree at most $N$. The power is the real power, and the
natural-number total degree is compared with $N$ in $\mathbb{R}$.

Source: B. K. Driver, *Analysis Tools with Applications*, University of California,
San Diego lecture notes (2003), Corollary 43.17 (Liouville's theorem), §43.1,
statement p. 909, proof p. 910,
https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf. -/
public theorem_wanted exists_polynomial_of_polynomial_growth
    (n : ℕ) (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : InnerProductSpace.HarmonicOnNhd u Set.univ)
    (N : ℝ) (hN : 0 ≤ N) (C : ℝ)
    (hbound : ∀ x, |u x| ≤ C * (1 + Real.rpow ‖x‖ N)) :
    ∃ p : MvPolynomial (Fin n) ℝ,
      (p.totalDegree : ℝ) ≤ N ∧ ∀ x, MvPolynomial.eval (fun i => x i) p = u x

end MathlibExt.Analysis.HarmonicPolynomialGrowthWanted
