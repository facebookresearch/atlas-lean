/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Distributions.GaussianDensity

namespace MetaMathlibExt

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology

/-- **Gaussian local convergence on the integer lattice.** For a family of probability mass
functions $p_n$ on $\mathbb Z$ with finite second moments, let $\mu_n$ be its mean and let
$\sigma_n > 0$ be the square root of its variance. Gaussian local convergence is the predicate
$C$ on real rate sequences defined by
$$C(\varepsilon) \iff \varepsilon_n \to 0 \quad\text{and}\quad
\forall n \in \mathbb N,\ \forall x \in \mathbb R,\quad
\left|\sigma_n p_{n,\lfloor\mu_n+x\sigma_n\rfloor}
-\varphi(x)\right| \le \varepsilon_n,$$
where $\varphi(x)=e^{-x^2/2}/\sqrt{2\pi}$ is the existing standard Gaussian density evaluated
on the singleton-coordinate vector $x$. The pointwise bound for every real $x$ expresses the
uniform supremum bound in the unit-lattice convention. The masses are zero outside each
probability mass function's support.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University
Press, 2009, §IX.9, Definition IX.4 and Equation (81), p. 695; first paragraph on p. 696. -/
public def_wanted gaussianLocalConvergence (p : ℕ → PMF ℤ) (μ σ : ℕ → ℝ)
    (hsecond : ∀ n : ℕ, MemLp (fun k : ℤ => (k : ℝ)) 2 (p n).toMeasure)
    (hmean : ∀ n : ℕ, μ n = ∫ k : ℤ, (k : ℝ) ∂(p n).toMeasure)
    (hstd : ∀ n : ℕ,
      σ n = Real.sqrt (variance (fun k : ℤ => (k : ℝ)) (p n).toMeasure))
    (hpos : ∀ n : ℕ, 0 < σ n) :
    { C : (ℕ → ℝ) → Prop //
      ∀ ε : ℕ → ℝ, C ε ↔
        Tendsto ε atTop (𝓝 0) ∧
          ∀ (n : ℕ) (x : ℝ),
            |σ n * (p n (Int.floor (μ n + x * σ n))).toReal -
              stdGaussianPDFReal (WithLp.toLp 2 (fun _ : Fin 1 => x))| ≤ ε n }

end

end MetaMathlibExt
