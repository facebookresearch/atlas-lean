/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MathlibExt.Analysis.ODE.GronwallIntegral

namespace MetaMathlibExt

@[expose] public section

open Set

/-- **Uniqueness for the integral equation of equilibrium mean–variance investment.**
For real `r` and positive `σ`, `β`, `γ`, and `T`, the equation
`c(t) = β / (γ * σ²) * (exp(-∫ₜᵀ (r + β * c(s) + σ² * c(s)²) ds) +
γ * exp(-∫ₜᵀ σ² * c(s)² ds) - γ)` has at most one continuous solution on `[0, T]`.
Candidates are represented by functions `ℝ → ℝ`; continuity, the equation, and equality
are restricted to `[0, T]`.

Source: T. Björk, A. Murgoci and X. Y. Zhou, "Mean–variance portfolio optimization with
state-dependent risk aversion", Mathematical Finance 24(1):1–24 (2014), Section 4.4,
equation (13) and the uniqueness part of Theorem 4.2,
https://doi.org/10.1111/j.1467-9965.2011.00515.x.
The volatility is constant, as in Section 2.1 and iteration (17). -/
public theorem_wanted eqOn_of_equilibriumMeanVarianceIntegral
    (r σ β γ T : ℝ) (hσ : 0 < σ) (hβ : 0 < β) (hγ : 0 < γ) (hT : 0 < T)
    {c₁ c₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn c₁ (Icc 0 T)) (hc₂ : ContinuousOn c₂ (Icc 0 T))
    (hEq₁ : ∀ t ∈ Icc 0 T,
      c₁ t = β / (γ * σ ^ 2) *
        (Real.exp (-(∫ s in t..T, r + β * c₁ s + σ ^ 2 * (c₁ s) ^ 2)) +
          γ * Real.exp (-(∫ s in t..T, σ ^ 2 * (c₁ s) ^ 2)) - γ))
    (hEq₂ : ∀ t ∈ Icc 0 T,
      c₂ t = β / (γ * σ ^ 2) *
        (Real.exp (-(∫ s in t..T, r + β * c₂ s + σ ^ 2 * (c₂ s) ^ 2)) +
          γ * Real.exp (-(∫ s in t..T, σ ^ 2 * (c₂ s) ^ 2)) - γ)) :
    EqOn c₁ c₂ (Icc 0 T)

end

end MetaMathlibExt
