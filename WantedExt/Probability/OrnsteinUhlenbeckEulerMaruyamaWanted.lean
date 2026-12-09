/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.OrnsteinUhlenbeckDeterministicStart

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Euler-Maruyama scheme for the OU process.**
On a probability space $(\Omega,\mathcal F,P)$, fix real parameters $\theta,h>0$ and
$\mu,\sigma,x_0\in\mathbb R$. Let $(\varepsilon_k)_{k\ge0}$ be independent real innovations,
each with law $\mathcal N(0,\sigma^2h)$ under $P$ (variance $\sigma^2h$, possibly zero).
The scheme on the grid $t_k=kh$ is a sequence of functions $X_k:\Omega\to\mathbb R$ with
$X_0(\omega)=x_0$ and
$X_{k+1}(\omega)=X_k(\omega)-\theta(X_k(\omega)-\mu)h+\varepsilon_k(\omega)$
for every $k\in\mathbb N$ and every $\omega\in\Omega$.

Source: D. J. Higham, [An Algorithmic Introduction to Numerical Simulation of Stochastic
Differential Equations](https://doi.org/10.1137/S0036144500378302), SIAM Review 43 (2001),
§2 and §4, equation (4.3), specialised to linear drift and constant noise. -/
def_wanted ouEulerMaruyama {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (θ μ σ h x₀ : ℝ) (hθ : 0 < θ) (hh : 0 < h)
    (ε : ℕ → Ω → ℝ)
    (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 (Real.toNNReal (σ ^ 2 * h))) P)
    (hε_indep : iIndepFun ε P) :
    {X : ℕ → Ω → ℝ //
      (∀ ω, X 0 ω = x₀) ∧
        ∀ k ω, X (k + 1) ω = X k ω - θ * (X k ω - μ) * h + ε k ω}

end ProbabilityTheory
