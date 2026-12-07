/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.KimuraAsymptotics
public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
public import Domains.Biology.PopulationGenetics.Diffusion.PoissonRandomField
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.PoissonRandomFieldFixationRateWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
open MathlibExt.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess

/-- The number of eventually fixed mutants among `A ω` arrivals at distinct sites.
Each site's time is measured from the arrival of its mutant. -/
noncomputable def eventualFixationCount {Ω : Type*} (A : Ω → ℕ)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range (A ω),
    if ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X i t ω = 1 then 1 else 0

/-- Expected number of mutations originating in one scaled time unit that eventually fix. -/
noncomputable def fixationRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℕ) (X : ℕ → ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, (eventualFixationCount A X ω : ℝ) ∂μ

/-- **Fixation rate of the Poisson random field.** For `θ ≥ 0` and fixed real scaled
selection `σ = 2Ns`, each new mutant among `2N` gene copies starts at `1/(2N)` and
follows the Wright–Fisher diffusion without further mutation. Site paths are independent,
and mutation arrivals are independent of each site's subsequent path. `A N` counts arrivals
in `2N` generations, one scaled time unit; its mean is `2N * (θ/2)`. Measurability and
integrability of this arrival count express the finite expected mutation input.

The fixation probability is Kimura's `u_σ(1/(2N))`, and the expected count of eventual
fixers is `R_N = 2N * (θ/2) * u_σ(1/(2N))`. As `N → ∞` with `σ` fixed, this converges
to `θ * kimuraSlope σ / 2`, equal to `θσ/(1 - exp(-2σ))` for `σ ≠ 0`. For neutral
selection it is exactly `θ/2` for every positive population size. At each `0 < x < 1`,
the limiting rate is the current `σF(x) - F'(x)/2` with
`F(y) = y(1-y) * prfDensity θ σ y`. The positive-size restriction expresses a population
containing a new copy; it excludes division by zero at `N = 0`.

Sources: S. A. Sawyer and D. L. Hartl, *Population genetics of polymorphism and divergence*,
Genetics 132 (1992), 1161–1176, p. 1165, (7), (10)–(12) and Table 1, and p. 1174,
Theorem 2, https://doi.org/10.1093/genetics/132.4.1161;
R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
§7.4, Example 7.12, §7.11, (7.63), and §7.11.1 (his `γ` is `σ` here),
https://doi.org/10.1007/978-0-387-78168-6. -/
theorem_wanted fixationRate_limit_and_current
    (θ σ : ℝ) (hθ : 0 ≤ θ) (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℕ) (ℱ : ℕ → ℕ → Filtration ℝ≥0 mΩ)
    (X : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (hA : ∀ N, 0 < N → Measurable (A N))
    (hAint : ∀ N, 0 < N → Integrable (fun ω => (A N ω : ℝ)) μ)
    (hAmean : ∀ N, 0 < N → ∫ ω, (A N ω : ℝ) ∂μ = 2 * (N : ℝ) * (θ / 2))
    (hX : ∀ N, 0 < N → ∀ i, IsWrightFisherSolution σ (ℱ N i) μ (X N i))
    (hX0 : ∀ N, 0 < N → ∀ i, ∀ᵐ ω ∂μ, X N i 0 ω = 1 / (2 * (N : ℝ)))
    (hsites : ∀ N, 0 < N → iIndepFun (fun i ω t => X N i t ω) μ)
    (hinput : ∀ N, 0 < N → ∀ i, IndepFun (A N) (fun ω t => X N i t ω) μ) :
    (∀ N, 0 < N →
      Integrable (fun ω => (eventualFixationCount (A N) (X N) ω : ℝ)) μ ∧
      (∀ i, μ.real {ω | ∃ t₀ : ℝ≥0, ∀ t ≥ t₀, X N i t ω = 1} =
        kimuraFixation σ (1 / (2 * (N : ℝ)))) ∧
      fixationRate μ (A N) (X N) =
        2 * (N : ℝ) * (θ / 2) * kimuraFixation σ (1 / (2 * (N : ℝ)))) ∧
    Tendsto (fun N => fixationRate μ (A N) (X N)) atTop (𝓝 (θ * kimuraSlope σ / 2)) ∧
    (σ ≠ 0 → θ * kimuraSlope σ / 2 = θ * σ / (1 - Real.exp (-2 * σ))) ∧
    (σ = 0 → ∀ N, 0 < N → fixationRate μ (A N) (X N) = θ / 2) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      σ * (x * (1 - x) * prfDensity θ σ x) -
        deriv (fun y => y * (1 - y) * prfDensity θ σ y) x / 2 = θ * kimuraSlope σ / 2)

end WantedExt.Biology.PoissonRandomFieldFixationRateWanted
