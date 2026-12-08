/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace WantedExt.Biology.VolzEquationsWanted

/-- The series `g_j(x) = ∑_k k (k - 1) ⋯ (k - j + 1) x^(k - j) p_k`, written as the integral of
`k.descFactorial j * x ^ (k - j)` against the degree law `ν`, with `p_k = ν {k}`. Terms with `k < j`
vanish, an integral that does not converge is read as `0`, and the definition accepts any measure
`ν` on `ℕ` and every real `x`. At `x = 1` it is the `j`-th factorial moment of `ν`. -/
noncomputable def factorialPgf (ν : Measure ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  ∫ k, (k.descFactorial j : ℝ) * x ^ (k - j) ∂ν

/-- The infectious-edge component of Volz's vector field,
`r p_S p_I θ g₂(θ) / g₁(θ) - r p_I (1 - p_I) - μ p_I`, where `g_j` is `factorialPgf ν j`, `r` is the
transmission rate, `μ` the recovery rate, `θ` the probability of no transmission along an edge, and
`p_S`, `p_I` the conditional neighbor probabilities at a susceptible endpoint; division by zero is
read as `0`, and the expression is defined for every real argument. Volz (2008), as Miller (2011,
Section 3.1) restates it, has `dp_I/dt = r p_S p_I θ g″(θ) / g′(θ) - r p_I (1 - p_I) - μ p_I` for
probabilities `θ ∈ (0, 1]`. -/
noncomputable def infectiousRhs (ν : Measure ℕ) (r μ θ pS pI : ℝ) : ℝ :=
  r * pS * pI * θ * (factorialPgf ν 2 θ / factorialPgf ν 1 θ) -
    r * pI * (1 - pI) - μ * pI

/-- Solutions of Volz's equations on `t ≥ 0`: for every `t ≥ 0`, `θ(t) ∈ (0, 1]`;
`p_I(t), p_S(t) ∈ [0, 1]` with `p_I + p_S ≤ 1`; `S(t), I(t) ∈ [0, 1]` with `S + I ≤ 1`;
`S(t) = g(θ(t))`, where `g(x) = ∑_k p_k x^k` is the generating function of `ν`; and, with right
derivatives at `t = 0`, `θ' = -r p_I θ`, `p_I' = infectiousRhs ν r μ θ p_S p_I`,
`p_S' = r p_S p_I (1 - θ g₂(θ) / g₁(θ))` and `I' = r p_I θ g₁(θ) - μ I`, where `g_j` is
`factorialPgf ν j` and division by zero is read as `0`. A positive mean degree, which keeps `g₁(θ)`
positive, is a hypothesis of `volz_equations`, not part of this predicate. Volz (2008), as Miller
(2011, Section 3.1) restates it, states the system for probabilities `θ ∈ (0, 1]`. -/
structure IsSolution (ν : Measure ℕ) (r μ : ℝ) (θ pI pS S I : ℝ → ℝ) : Prop where
  /-- The probability of no transmission along an edge is positive at finite time. -/
  theta_mem : ∀ t, 0 ≤ t → θ t ∈ Ioc 0 1
  /-- The conditional neighbor probabilities form part of a probability vector. -/
  edge_probabilities : ∀ t, 0 ≤ t →
    pI t ∈ Icc 0 1 ∧ pS t ∈ Icc 0 1 ∧ pI t + pS t ≤ 1
  /-- Susceptible and infectious fractions form part of a normalized population vector. -/
  population_fractions : ∀ t, 0 ≤ t →
    S t ∈ Icc 0 1 ∧ I t ∈ Icc 0 1 ∧ S t + I t ≤ 1
  /-- Susceptibility is the degree average of `θ t ^ k`. -/
  susceptible_eq : ∀ t, 0 ≤ t → S t = MathlibExt.Probability.pgf id ν (θ t)
  /-- The first Volz equation, with a right derivative at zero. -/
  theta_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt θ (-r * pI t * θ t) (Ici 0) t
  /-- The second Volz equation. -/
  infectious_edge_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt pI (infectiousRhs ν r μ (θ t) (pS t) (pI t)) (Ici 0) t
  /-- The third Volz equation. -/
  susceptible_edge_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt pS
      (r * pS t * pI t * (1 - θ t * factorialPgf ν 2 (θ t) /
        factorialPgf ν 1 (θ t))) (Ici 0) t
  /-- Infectious individuals arise through incidence and recover at rate `μ`. -/
  infectious_deriv : ∀ t, 0 ≤ t →
    HasDerivWithinAt I
      (r * pI t * θ t * factorialPgf ν 1 (θ t) - μ * I t) (Ici 0) t

/-- Volz's deterministic large-population configuration-model SIR equations and consequences.
The probability measure `ν` is the normalized nonnegative degree law, with
`p_k = ν.real {k}` and `g = MathlibExt.Probability.pgf id ν`. Finite first and second
factorial moments give `g′` and `g″` as `factorialPgf ν 1` and `factorialPgf ν 2` within
`[0, 1]`, including one-sided endpoint derivatives. The mean is positive; solutions use
positive no-transmission probabilities at finite times, so the conditional denominators
are nonzero. The definition `IsSolution` states all three Volz equations, `S = g ∘ θ`,
the infectious-fraction equation, and probability-vector constraints.

For such trajectories, `θ` and `S` are non-increasing and minus the susceptible derivative
is the incidence. The derivative of the infectious component at `(θ, pS, pI) = (1, 1, 0)`
with respect to `pI` is `(r + μ) * (R₀ - 1)`, where `R₀` is per-edge transmissibility
`r / (r + μ)` times the mean excess degree. A limiting `θLimit` gives the ever-infected
population fraction `1 - g θLimit` (including infections present initially).
For Poisson degrees the PGF is exponential, the derivative ratio is `λ * θ`, and
`R₀ = λ * r / (r + μ)`. The phrase “heavier-tailed at the same mean” is interpreted
precisely as a strictly larger second factorial moment at equal positive mean.
No stochastic convergence or existence of the deterministic trajectories is asserted.

Sources: E. Volz, “SIR dynamics in random networks with heterogeneous connectivity”,
Journal of Mathematical Biology 56 (2008), 293–310,
https://doi.org/10.1007/s00285-007-0116-4;
J. C. Miller, “A note on a paper by Erik Volz: SIR dynamics in random networks”,
Journal of Mathematical Biology 62 (2011), 349–358,
https://doi.org/10.1007/s00285-010-0337-9. -/
theorem_wanted volz_equations
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : Integrable (fun k : ℕ => (k : ℝ)) ν)
    (hsecond : Integrable (fun k : ℕ => (k.descFactorial 2 : ℝ)) ν)
    (hmean_pos : 0 < factorialPgf ν 1 1)
    (r μ : ℝ) (hr : 0 < r) (hμ : 0 < μ) :
    let g := MathlibExt.Probability.pgf id ν
    let g₁ := factorialPgf ν 1
    let g₂ := factorialPgf ν 2
    let R₀ := r / (r + μ) * (g₂ 1 / g₁ 1)
    (∀ x ∈ Icc (0 : ℝ) 1,
      g x = ∑' k : ℕ, ν.real {k} * x ^ k ∧
      HasDerivWithinAt g (g₁ x) (Icc 0 1) x ∧
      HasDerivWithinAt g₁ (g₂ x) (Icc 0 1) x) ∧
    g₁ 1 = ∑' k : ℕ, (k : ℝ) * ν.real {k} ∧
    g₂ 1 = ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ν.real {k} ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, 0 < g₁ x) ∧
    R₀ = r / (r + μ) *
      ((∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ν.real {k}) /
        (∑' k : ℕ, (k : ℝ) * ν.real {k})) ∧
    (r * g₂ 1 / g₁ 1 - r - μ = (r + μ) * (R₀ - 1)) ∧
    HasDerivAt (infectiousRhs ν r μ 1 1) ((r + μ) * (R₀ - 1)) 0 ∧
    ((0 < (r + μ) * (R₀ - 1)) ↔ 1 < R₀) ∧
    (∀ θ pI pS S I : ℝ → ℝ, IsSolution ν r μ θ pI pS S I →
      AntitoneOn θ (Ici 0) ∧ AntitoneOn S (Ici 0) ∧
      (∀ t, 0 ≤ t →
        HasDerivWithinAt S (-r * pI t * θ t * g₁ (θ t)) (Ici 0) t) ∧
      (∀ θLimit ∈ Icc (0 : ℝ) 1, Tendsto θ atTop (𝓝 θLimit) →
        Tendsto (fun t => 1 - S t) atTop (𝓝 (1 - g θLimit)))) ∧
    (∀ lambda : ℝ≥0, 0 < lambda →
      (∀ x : ℝ,
        MathlibExt.Probability.pgf id (poissonMeasure lambda) x =
          Real.exp ((lambda : ℝ) * (x - 1)) ∧
        x * factorialPgf (poissonMeasure lambda) 2 x /
          factorialPgf (poissonMeasure lambda) 1 x = (lambda : ℝ) * x) ∧
      r / (r + μ) * (factorialPgf (poissonMeasure lambda) 2 1 /
        factorialPgf (poissonMeasure lambda) 1 1) = (lambda : ℝ) * r / (r + μ)) ∧
    (∀ ν' : Measure ℕ, IsProbabilityMeasure ν' →
      Integrable (fun k : ℕ => (k : ℝ)) ν' →
      Integrable (fun k : ℕ => (k.descFactorial 2 : ℝ)) ν' →
      factorialPgf ν' 1 1 = g₁ 1 → g₂ 1 < factorialPgf ν' 2 1 →
      R₀ < r / (r + μ) * (factorialPgf ν' 2 1 / factorialPgf ν' 1 1))

end WantedExt.Biology.VolzEquationsWanted
