/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EulerLotka
public import Domains.Biology.Epidemiology.SEIR
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.ErlangReproductionNumberWanted

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open MathlibExt.Biology.Epidemiology

/-- Probability of infectiousness at infection age `a`, for independent latent and infectious
periods with Erlang shapes `m`, `n` and rates `m * σ`, `n * γ`, respectively. -/
noncomputable def infectiousProbability (m n : ℕ) (σ γ a : ℝ) : ℝ :=
  ((gammaMeasure (m : ℝ) (m * σ)).prod (gammaMeasure (n : ℝ) (n * γ))).real
    {p : ℝ × ℝ | p.1 ≤ a ∧ a < p.1 + p.2}

/-- The Erlang growth-rate conversion
`r / γ * (1 + r / (m * σ)) ^ m / (1 - (1 + r / (n * γ)) ^ (-n))`, for latent and infectious
shapes `m`, `n` with means `1 / σ`, `1 / γ`. For `m, n ≥ 1`, `σ, γ, r > 0`, independent latent
and infectious periods and constant infectivity while infectious, it is the reproduction number
implied by the growth rate `r` (`reproductionNumber_erlang`). -/
noncomputable def erlangGrowthConversion (m n : ℕ) (σ γ r : ℝ) : ℝ :=
  r / γ * (1 + r / (m * σ)) ^ m / (1 - ((1 + r / (n * γ)) ^ n)⁻¹)

/-- **Reproduction number from growth with Erlang latent and infectious periods.** In a fully
susceptible population, independent latent and infectious periods have shapes `m ≥ 1`,
`n ≥ 1`, rates `m * σ`, `n * γ`, and means `1 / σ`, `1 / γ`, with `σ, γ > 0`.
Transmission occurs at constant rate `β > 0` throughout infectiousness. The positive growth
rate `r` is specified by the renewal Euler–Lotka equation `hgrowth`, the infection-age form
of growth of the disease-free linearization.

Expected total infectivity is `R₀ = β / γ`. The generation-interval density is
`γ * infectiousProbability m n σ γ`, and its Euler–Lotka reproduction number is `R₀`, equal
to `r / γ * (1 + r / (m * σ)) ^ m / (1 - (1 + r / (n * γ)) ^ (-n))`.
The reciprocal natural power below represents the negative integer power.
The exponential-period case agrees with the existing SEIR next-generation matrix.
At fixed means and growth rate, letting both shapes tend independently to infinity gives
the fixed-period conversion; letting `σ` tend to infinity with one infectious stage gives
the no-latency conversion. Increasing the latent shape increases both its conversion factor
and the implied reproduction number. The doubling time is `log 2 / r`.

The product measure in `infectiousProbability` encodes independence. Probability normalization
and integrability are conclusions, rather than extra assumptions about the generation law.
The gamma transforms are supplied by `ProbabilityTheory.mgf_gammaMeasure_of_lt`, and the
one-stage identification `R₀ = β / γ` by `SEIR.R0_eq`.

Sources: S. Sanche et al., "High contagiousness and rapid spread of severe acute respiratory
syndrome coronavirus 2", Emerging Infectious Diseases 26(7) (2020), 1470–1477, Results
("Estimating R0") and Appendix 2, https://doi.org/10.3201/eid2607.200282;
H. J. Wearing, P. Rohani and M. J. Keeling, "Appropriate models for the management of infectious
diseases", PLoS Medicine 2(7) (2005), e174, https://doi.org/10.1371/journal.pmed.0020174. -/
theorem_wanted reproductionNumber_erlang (m n : ℕ) (β σ γ r : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hr : 0 < r)
    (hgrowth : β * (∫ a in Ici (0 : ℝ),
      Real.exp (-r * a) * infectiousProbability m n σ γ a) = 1) :
    let R₀ := β / γ
    let g : Measure ℝ := volume.withDensity
      (fun a => ENNReal.ofReal (γ * infectiousProbability m n σ γ a))
    let t_d := Real.log 2 / r
    IntegrableOn (infectiousProbability m n σ γ) (Ici 0) ∧
      (∫ a in Ici (0 : ℝ), β * infectiousProbability m n σ γ a) = R₀ ∧
      IsProbabilityMeasure g ∧
      Integrable (fun a => Real.exp (-r * a)) g ∧
      EulerLotka.reproductionNumber g r = R₀ ∧
      R₀ = erlangGrowthConversion m n σ γ r ∧
      (m = 1 → n = 1 →
        R₀ = (1 + r / σ) * (1 + r / γ) ∧
        NextGenerationMatrix.R0 !![0, β; 0, 0] !![σ, 0; -σ, γ] = R₀) ∧
      Tendsto (fun mn : ℕ × ℕ => erlangGrowthConversion mn.1 mn.2 σ γ r)
        (atTop ×ˢ atTop)
        (𝓝 (r / γ * Real.exp (r / σ) / (1 - Real.exp (-r / γ)))) ∧
      Tendsto (fun s : ℝ => erlangGrowthConversion m 1 s γ r)
        atTop (𝓝 (1 + r / γ)) ∧
      StrictMonoOn (fun k : ℕ => (1 + r / (k * σ)) ^ k) (Ici 1) ∧
      StrictMonoOn (fun k : ℕ => erlangGrowthConversion k n σ γ r) (Ici 1) ∧
      0 < t_d ∧ Real.exp (r * t_d) = 2

end WantedExt.Biology.ErlangReproductionNumberWanted
