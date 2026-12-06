/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.MutationalSignatures.PowerPosterior

/-! # Power posterior for Poisson nonnegative matrix factorization -/

@[expose] public section

namespace WantedExt.Biology.PowerPosteriorWanted

open MeasureTheory ProbabilityTheory Topology
open Cslib.Bioinformatics.MutationalSignatures.PoissonNMF
open scoped ENNReal NNReal

/-- For independent Poisson mutation counts with nonnegative loadings and probability-vector
signatures (`Params`), the power posterior is the likelihood raised to `ξ ∈ [0, 1]`, times the
prior, divided by its integral. For positive finite evidence it is a probability density;
power zero gives the normalized prior and power one gives the standard posterior formula.
Its log density adds `ξ` times the summed Poisson log likelihood to the log prior and the
parameter-independent constant `-log Z`. Thus scaling the log likelihood gives the powered
sampling target.

The parameter space has a reference measure, and the prior and parameter map are measurable.
Prior normalization is required for the power-zero endpoint. Densities take values in `[0, ∞]`;
logs take values in the extended reals, with `log 0 = -∞` and `0 * (-∞) = 0`, so zero Poisson
rates and likelihoods are allowed. The power-one quotient is a posterior density whenever its
own evidence is positive and finite, by the same statement instantiated with `ξ = 1`.

Source: C. Xue, J. W. Miller, S. L. Carter and J. H. Huggins, "Robust discovery of mutational
signatures using power posteriors", PLoS Computational Biology 22 (2026), e1014372, Methods,
"Model and sparsity-inducing prior" and "The power posterior", Eqs. (1)–(2), (6)–(8),
https://doi.org/10.1371/journal.pcbi.1014372. The simulation-based choice of power is context. -/
public theorem_wanted powerPosterior_spec
    (J K I Θ : Type*) [Fintype J] [Fintype K] [Fintype I] [MeasurableSpace Θ]
    (ν : Measure Θ) (π₀ : Θ → ℝ≥0∞) (par : Θ → Params J K I)
    (hpar : Measurable par) (hπ₀ : Measurable π₀)
    (hprior : ∫⁻ θ, π₀ θ ∂ν = 1) (X : J → I → ℕ) (ξ : unitInterval)
    (hZpos : 0 < normConst ν π₀ par X ξ) (hZfinite : normConst ν π₀ par X ξ < ∞) :
    (normConst ν π₀ par X ξ = ∫⁻ θ, likelihood X (par θ) ^ (ξ : ℝ) * π₀ θ ∂ν) ∧
    (∀ θ : Θ, powerPosterior ν π₀ par X ξ θ =
      likelihood X (par θ) ^ (ξ : ℝ) * π₀ θ / normConst ν π₀ par X ξ) ∧
    Measurable (powerPosterior ν π₀ par X ξ) ∧
    (∫⁻ θ, powerPosterior ν π₀ par X ξ θ ∂ν = 1) ∧
    IsProbabilityMeasure (ν.withDensity (powerPosterior ν π₀ par X ξ)) ∧
    (powerPosterior ν π₀ par X 0 = π₀) ∧
    (powerPosterior ν π₀ par X 1 =
      fun θ ↦ likelihood X (par θ) * π₀ θ / ∫⁻ θ', likelihood X (par θ') * π₀ θ' ∂ν) ∧
    (∀ θ : Θ, ENNReal.log (powerPosterior ν π₀ par X ξ θ) =
      -ENNReal.log (normConst ν π₀ par X ξ) + ENNReal.log (π₀ θ) +
        (ξ : ℝ) * ∑ j, ∑ i, ENNReal.log (poissonMeasure ((par θ).rate j i) {X j i}))

end WantedExt.Biology.PowerPosteriorWanted
