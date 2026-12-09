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

/-- **Euler–Maruyama scheme for the Ornstein–Uhlenbeck process.** For the scalar equation
`dX = -θ (X - μ) dt + σ dB`, let `θ > 0`, `h > 0`, and let the long-run mean `μ`,
noise amplitude `σ`, and deterministic start `x₀` be arbitrary reals. Given independent
innovations `ε k` with law `N(0, σ² h)` under the probability measure `P`, the scheme is
a sequence on the grid `t_k = k h` satisfying, on every path, `X 0 = x₀` and
`X (k + 1) = X k - θ (X k - μ) h + ε k`. This recursion is the Gaussian AR(1) scheme
around `μ` with coefficient `1 - θ h`: equivalently,
`X (k + 1) - μ = (1 - θ h) (X k - μ) + ε k`. Its innovation variance is `σ² h`,
represented by `Real.toNNReal (σ ^ 2 * h)`.

Source: D. J. Higham, “An Algorithmic Introduction to Numerical Simulation of Stochastic
Differential Equations”, SIAM Review 43 (2001), §4, equation (4.3), specialized to linear
drift and constant noise, https://doi.org/10.1137/S0036144500378302. -/
def_wanted ouEulerMaruyama {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (θ μ σ h x₀ : ℝ) (hθ : 0 < θ) (hh : 0 < h)
    (ε : ℕ → Ω → ℝ)
    (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 (Real.toNNReal (σ ^ 2 * h))) P)
    (hε_indep : iIndepFun ε P) :
    {X : ℕ → Ω → ℝ //
      (∀ ω, X 0 ω = x₀) ∧
        ∀ k ω, X (k + 1) ω = X k ω - θ * (X k ω - μ) * h + ε k ω}

end ProbabilityTheory
