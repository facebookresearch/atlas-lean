/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Steady-state substrate mean under randomly fluctuating catalytic rate -/

@[expose] public section

namespace WantedExt.Biology.FluctuatingCatalyticRateWanted

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- Integrated catalytic rate along the speed-`c` trajectory `X`, from time `0` to `t`.
Nonnegative time is supplied by `Real.toNNReal`; on the substrate time domain `t ≥ 0`,
the integrand evaluates the enzyme at time `c * u`. -/
noncomputable def accumulatedRate {ι Ω : Type*} (γ : ι → ℝ)
    (X : ℝ≥0 → Ω → ι) (c : ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, γ (X (Real.toNNReal ((c : ℝ) * u)) ω)

/-- Variation-of-constants solution of `S' = k_in - γ(X(c*t)) * S`, with initial
substrate `S₀ ω`. -/
noncomputable def substrate {ι Ω : Type*} (γ : ι → ℝ)
    (X : ℝ≥0 → Ω → ι) (k_in : ℝ) (S₀ : Ω → ℝ) (c : ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  S₀ ω * Real.exp (-accumulatedRate γ X c t ω) +
    k_in * ∫ s in (0 : ℝ)..t,
      Real.exp (-(accumulatedRate γ X c t ω - accumulatedRate γ X c s ω))

/-- The expected substrate at time `t` for enzyme speed `c`: the integral over `ω` with respect to
`P` of `substrate γ X k_in S₀ c t ω`, the pathwise substrate with rate `γ`, enzyme path `X`, inflow
`k_in` and initial substrate `S₀`; the integral is `0` when this function is not `P`-integrable. -/
noncomputable def expectedSubstrate {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ι → ℝ) (X : ℝ≥0 → Ω → ι) (k_in : ℝ)
    (S₀ : Ω → ℝ) (c : ℝ≥0) (t : ℝ) : ℝ :=
  ∫ ω, substrate γ X k_in S₀ c t ω ∂P

/-- **Steady-state substrate mean under randomly fluctuating catalytic rate.**
On a finite nonempty state space, let `Q` be an irreducible rate matrix, `π` its
stationary probability vector, and `γ` strictly positive. The jointly measurable process
`X` has the stationary CTMC path law with transition semigroup `exp(t • Q)`.
For nonnegative inflow and an integrable nonnegative initial substrate, the expectation of
the pathwise ODE solution converges, for every speed `c ≥ 0`, to
`k_in * πᵀ (diag γ - c Q)⁻¹ 1`; the matrix in this expression is invertible.
Complex diagonalization of `diag(γ⁻¹) Q` gives the spectral formula, using columns of
one invertible `U` and rows of its inverse. The mean tends to `k_in / E_π[γ]` at infinite
speed and to `k_in * E_π[1/γ]` at zero speed, and lies between these values at every speed.

`Matrix.IsIndecomposable` expresses irreducibility: every pair of states is connected
by a directed path of nonzero entries, equivalently positive off-diagonal jump rates.
Joint measurability and integrability make the stochastic ODE and its expectation precise.
Speeds use `ℝ≥0`, whose neighbourhood filter at `0` gives the one-sided slow limit.

Source: Ankit Gupta, Andreas Milias-Argeitis and Mustafa Khammash,
"Dynamic disorder in simple enzymatic reactions induces stochastic amplification of
substrate", Journal of the Royal Society Interface 14 (2017), 20170311,
https://doi.org/10.1098/rsif.2017.0311; arXiv:1704.08933, Proposition 2.1 and Theorem 2.2,
https://doi.org/10.48550/arXiv.1704.08933. -/
theorem_wanted steady_state_substrate_mean {ι Ω : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (Q : Matrix ι ι ℝ) (hQ : IsRateMatrix Q) (hirreducible : Q.IsIndecomposable)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1) (hπstationary : π ᵥ* Q = 0)
    (X : ℝ≥0 → Ω → ι) (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π)
    (k_in : ℝ) (hk_in : 0 ≤ k_in) (S₀ : Ω → ℝ)
    (hS₀ : Integrable S₀ P) (hS₀nonneg : ∀ᵐ ω ∂P, 0 ≤ S₀ ω) :
    ∃ m_eq : ℝ≥0 → ℝ,
      (∀ c : ℝ≥0,
        IsUnit (diagonal γ - (c : ℝ) • Q) ∧
        (∀ t : ℝ, 0 ≤ t → Integrable (substrate γ X k_in S₀ c t) P) ∧
        Tendsto (expectedSubstrate P γ X k_in S₀ c) atTop (nhds (m_eq c)) ∧
        m_eq c = k_in * dotProduct π ((diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ (1 : ι → ℝ))) ∧
      (∀ (U : Matrix ι ι ℂ) (eigenvalues : ι → ℂ), IsUnit U →
        diagonal (fun i => (γ i : ℂ)⁻¹) * Q.map Complex.ofReal =
          U * diagonal eigenvalues * U⁻¹ →
        ∀ c : ℝ≥0,
          (m_eq c : ℂ) = (k_in : ℂ) * ∑ i,
            (dotProduct (fun j => (π j : ℂ)) (fun j => U j i) *
              dotProduct (fun j => U⁻¹ i j) (fun j => (γ j : ℂ)⁻¹)) /
                (1 - ((c : ℝ) : ℂ) * eigenvalues i)) ∧
      Tendsto m_eq atTop (nhds (k_in / ∑ i, π i * γ i)) ∧
      Tendsto m_eq (nhds (0 : ℝ≥0)) (nhds (k_in * ∑ i, π i / γ i)) ∧
      (∀ c : ℝ≥0,
        k_in / (∑ i, π i * γ i) ≤ m_eq c ∧ m_eq c ≤ k_in * ∑ i, π i / γ i)

end WantedExt.Biology.FluctuatingCatalyticRateWanted
