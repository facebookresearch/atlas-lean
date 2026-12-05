/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# The quasi-stationary law of a subcritical neutral multitype branching diffusion

Burden and Griffiths (2023; numbered as in arXiv:2107.13197v3 throughout) model a population of `d`
allele types by the neutral multitype Feller diffusion
(`MathlibExt.Probability.MultitypeFellerDiffusion`) with diffusion coefficient `1/2`, Malthusian
growth parameter `α` and mutation rate matrix `γ`, with generator
`𝓛 = ½ ∑ᵢ xᵢ ∂²/∂xᵢ² + α ∑ᵢ xᵢ ∂/∂xᵢ + ∑ᵢ ∑ⱼ γⱼᵢ xⱼ ∂/∂xᵢ`
(`Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching`). Its total size is a Feller
diffusion, which for `α < 0` dies out almost surely (their Section 3). Its quasi-stationary
distribution is the Yaglom limit, the limit as `t → ∞` of the law of `X(t)` given survival
(`∑ᵢ Xᵢ(t) > 0`).

Burden and Griffiths (2023, Theorem 1) compute its Laplace transform `ζ(φ)` to first order in the
overall mutation rate `θ`, where `γ = ½ θ (P - 1)` for a stochastic matrix `P`, after normalising
`α` to `-1/2` (their Section 5.1, where any `α < 0` reduces to this case by the substitutions
`φ ↦ φ / (2|α|)` and `θ ↦ θ / (2|α|)`):

$$\zeta(\varphi) = \sum_{i=1}^d \frac{\pi_i}{1 + \varphi_i}
  - \theta \sum_{i,j=1}^d \pi_j P_{ji} (1 + \varphi_i)
    \Big(\frac{1}{1 + \varphi_j} - \frac{1}{1 + \varphi_i}\Big)^2
    \frac{\log(1 + \varphi_i)}{\varphi_i} + o(\theta)$$

as `θ → 0`, with `π` the stationary distribution of the irreducible matrix `P`. The leading term is
the Laplace transform of the mixture, with weights `πᵢ`, of the exponential laws of mean `1` on the
coordinate axes (their Remark 1).

## Main statements

* `quasiStationaryLaplace_firstOrder`: the expansion of `ζ(φ)` to first order in `θ`.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3: Sections 2 and 3,
  Lemma 1, Section 5.1, Theorem 1 and Remark 1.
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics Matrix

namespace WantedExt.Biology.PopulationGenetics.Diffusion.MultitypeBranchingQuasiStationaryWanted

open MathlibExt.Probability.MultitypeFellerDiffusion
open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

/-- **Quasi-stationary allele distribution of a subcritical neutral multitype branching diffusion,
to first order in the mutation rate** (Burden and Griffiths 2023, Theorem 1, numbered as in
arXiv:2107.13197v3). Let `P` be an irreducible stochastic `d × d` matrix (`Matrix.rowStochastic`,
`Matrix.IsIrreducible`) and `π` a stationary distribution of `P`: `πᵢ ≥ 0`, `∑ᵢ πᵢ = 1` and
`π P = π`. Let `x₀ᵢ ≥ 0` with `∑ᵢ x₀ᵢ = 1`. For each overall mutation rate `θ > 0`, let `μ θ` be
a family of measures that solves the Kolmogorov forward equation (`SolvesForwardEquation`) of the
neutral multitype Feller diffusion with diffusion coefficient `1/2`, Malthusian growth parameter
`α = -1/2` and mutation rate matrix `γ = ½ θ (P - 1)` (`mutationRateMatrix θ P`), started at `x₀`:
the equation `d/dt E[f(X(t))] = E[(𝓛 f)(X(t))]` that the source states for the laws of the
diffusion (its Eq. (4), which it calls a backward Kolmogorov equation), on the exponentials
`f(x) = e^{-φ·x}`. Fix `φ` with `φᵢ > 0` for all `i`, and suppose that for each `θ > 0` the
Laplace transform at `φ` of `μ θ t` conditioned on a positive total mass (`survivalLaplace`) tends
to `ζ(θ)` as `t → ∞`. Then, as `θ → 0` with `θ > 0`,

$$\zeta(\theta) = \sum_{i=1}^d \frac{\pi_i}{1 + \varphi_i}
  - \theta \sum_{i,j=1}^d \pi_j P_{ji} (1 + \varphi_i)
    \Big(\frac{1}{1 + \varphi_j} - \frac{1}{1 + \varphi_i}\Big)^2
    \frac{\log(1 + \varphi_i)}{\varphi_i} + o(\theta).$$

The normalisation `α = -1/2` is the source's (Section 5.1); there, results for any `α < 0` follow
by the substitutions `φ ↦ φ / (2|α|)` and `θ ↦ θ / (2|α|)`. The source presupposes the limit
`ζ(θ)`, the Laplace transform of the quasi-stationary distribution (its Lemma 1); the statement
takes it as a hypothesis.

Source: C. J. Burden and R. C. Griffiths, "The stationary and quasi-stationary properties of
neutral multi-type branching process diffusions", Stochastic Models 39 (2023), 185–218,
https://doi.org/10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3,
https://arxiv.org/abs/2107.13197v3: Theorem 1 (Eqs. (30)–(32)), with the model of Section 2
(Eqs. (3)–(5)), Lemma 1 and Section 5.1 (Eqs. (27)–(28)). -/
theorem_wanted quasiStationaryLaplace_firstOrder {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin d)) (hP_irred : P.IsIrreducible) (π : Fin d → ℝ)
    (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1) (hπP : π ᵥ* P = π)
    (x₀ : Fin d → ℝ) (hx₀_nonneg : ∀ i, 0 ≤ x₀ i) (hx₀_sum : ∑ i, x₀ i = 1)
    (μ : ℝ → ℝ → Measure (Fin d → ℝ))
    (hμ : ∀ θ, 0 < θ → SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ P) x₀ (μ θ))
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) (ζ : ℝ → ℝ)
    (hζ : ∀ θ, 0 < θ → Tendsto (fun t => survivalLaplace (μ θ t) φ) atTop (𝓝 (ζ θ))) :
    (fun θ => ζ θ - (∑ i, π i / (1 + φ i) -
        θ * ∑ i, ∑ j, π j * P j i * (1 + φ i) * (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 *
          (Real.log (1 + φ i) / φ i))) =o[𝓝[>] 0] fun θ => θ

end WantedExt.Biology.PopulationGenetics.Diffusion.MultitypeBranchingQuasiStationaryWanted
