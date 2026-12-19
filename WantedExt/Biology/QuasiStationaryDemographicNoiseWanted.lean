/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.QuasiStationaryDemographicNoise
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal
open WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted

namespace PopulationDiffusion

/-- **Small demographic noise in the stochastic logistic diffusion.**

Take positive intrinsic growth `r`, competition `κ`, demographic variance scale `γ`, and
nonzero environmental amplitude `s`. The coefficient functions are `b(x) = x(r − κx)`,
`σ(x) = sx`, and `a(x) = γx`. For each intensity `ε ≥ 0`, assume a measurable family of
continuous absorbed diffusion laws started at each positive density: the one-dimensional
martingale problem has drift `b` and variance `ε²a + σ²`. The open one-dimensional orthant
is identified with the positive half-line by evaluating its sole coordinate.

For all sufficiently small `ε > 0`, extinction occurs in finite time almost surely from each
positive state. There is a unique QSD with positive, twice continuously differentiable Lebesgue
density `u ε`; its survival probability at time `t ≥ 0` is `exp (−λ(ε)t)`, with `λ(ε) > 0`.
As `ε ↓ 0` the rate tends to zero. If `r − |s|²/2 < 0`, integrals of all bounded continuous
tests on the closed half-line vanishing at zero tend to zero. If `r − |s|²/2 > 0`, the QSDs
converge weakly on the interior to the unique interior stationary probability of the zero-noise-
intensity model. Its positive density is the normalized Gibbs density with reference point `1`;
densities and their first two derivatives converge uniformly on every compact interior set.
No concentration alternative is asserted at equality.

Sources: Hening, Qi, Shen and Yi, *Population dynamics under demographic and environmental
stochasticity*, Ann. Appl. Probab. 34 (2024), 5615–5663, doi:10.1214/24-AAP2101;
arXiv:2207.08883v2, §2, stochastic logistic example, (2.1)–(2.6), Theorems A and B,
Lemma 3.4 and Proposition 3.1. This statement specializes to the logistic coefficients. -/
theorem_wanted logisticQsdConcentration (r κ γ s : ℝ)
    (hr : 0 < r) (hκ : 0 < κ) (hγ : 0 < γ) (hs : s ≠ 0)
    (P : ℝ → orthant 1 → Measure (Path 1)) (hP : ∀ ε ≥ 0, Measurable (P ε))
    (hLaw : ∀ ε ≥ 0, ∀ x, IsAbsorbedDiffusionLaw 1
      (fun _ => localVariance (fun y => s * y) (fun y => γ * y) ε)
      (fun z i => z i * (r - κ * z i)) x (P ε x)) :
    let coord := fun z : orthant 1 => z.val 0
    let interior := (volume : Measure ℝ).restrict (Ioi 0)
    let gibbs := fun x : ℝ =>
      Real.exp (∫ y in (1 : ℝ)..x, 2 * (y * (r - κ * y)) / (s * y) ^ 2) / (s * x) ^ 2
    ∃ (μ : ℝ → ProbabilityMeasure (orthant 1)) (u : ℝ → ℝ → ℝ) (rate : ℝ → ℝ),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∀ x, ∀ᵐ ω ∂P ε x, extinctionTime 1 ω < ⊤) ∧
        IsQSD 1 (P ε) (μ ε) ∧ (∀ ν, IsQSD 1 (P ε) ν → ν = (μ ε : Measure (orthant 1))) ∧
        ContDiffOn ℝ 2 (u ε) (Ioi 0) ∧ (∀ x > 0, 0 < u ε x) ∧
        (μ ε : Measure (orthant 1)).map coord = interior.withDensity (fun x => .ofReal (u ε x)) ∧
        0 < rate ε ∧ ∀ t, killedLaw 1 (P ε) (μ ε) t univ = .ofReal (Real.exp (-rate ε * t))) ∧
      Tendsto rate (𝓝[>] 0) (𝓝 0) ∧
      (r - |s| ^ 2 / 2 < 0 → ∀ f : ℝ≥0 →ᵇ ℝ, f 0 = 0 →
        Tendsto (fun ε => ∫ z, f (coord z).toNNReal ∂(μ ε : Measure (orthant 1)))
          (𝓝[>] 0) (𝓝 0)) ∧
      (0 < r - |s| ^ 2 / 2 → ∃ (ν : ProbabilityMeasure (orthant 1)) (u₀ : ℝ → ℝ),
        (∀ t, killedLaw 1 (P 0) ν t = ν) ∧
        (∀ ρ : ProbabilityMeasure (orthant 1), (∀ t, killedLaw 1 (P 0) ρ t = ρ) → ρ = ν) ∧
        ContDiffOn ℝ 2 u₀ (Ioi 0) ∧ (∀ x > 0, 0 < u₀ x) ∧
        (ν : Measure (orthant 1)).map coord = interior.withDensity (fun x => .ofReal (u₀ x)) ∧
        (∀ x > 0, u₀ x = gibbs x / ∫ y in Ioi 0, gibbs y) ∧
        Tendsto μ (𝓝[>] 0) (𝓝 ν) ∧ ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 →
          ∀ j : ℕ, j ≤ 2 → TendstoUniformlyOn (fun ε => iteratedDeriv j (u ε))
            (iteratedDeriv j u₀) (𝓝[>] 0) K)

end PopulationDiffusion
