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
# Quasi-stationary allele law of a subcritical neutral multitype branching diffusion
-/

@[expose] public section

namespace WantedExt.Biology.MultitypeBranchingQuasiStationaryWanted

open MeasureTheory Filter Topology Asymptotics Matrix
open MathlibExt.Probability.MultitypeFellerDiffusion
open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

/-- The survival-conditioned limiting Laplace transform of a neutral multitype branching
diffusion with growth parameter `α = -1/2` has the stated expansion to first order in the
overall mutation rate `θ → 0⁺`.

There are finitely many, nonzero in number, allele types (`d > 0`). The matrix `P` is
irreducible and row-stochastic, `π` is its stationary probability vector, and the initial
nonnegative masses `x₀` sum to one. For every `θ > 0`, `μ θ` satisfies the diffusion's
Kolmogorov forward equation on exponential test functions, with generator
`𝓛 = ½ ∑ᵢ xᵢ ∂ᵢ² + α ∑ᵢ xᵢ ∂ᵢ + ∑ᵢⱼ γⱼᵢ xⱼ ∂ᵢ`,
where `γ = (θ / 2) (P - I)`. The reused `SolvesForwardEquation` includes probability laws
carried by nonnegative masses and the initial law `δₓ₀`.

For fixed positive Laplace coordinates `φ`, assume for each `θ > 0` that the transform
conditioned on positive total mass, `survivalLaplace (μ θ t) φ`, tends to `ζ θ` as `t → ∞`.
Then `ζ θ` equals the stationary mixture term minus the displayed mutation correction,
with remainder `o(θ)` along the right-sided neighborhood of zero. The dependence of the
limit on `θ` is explicit; `P`, `π`, `x₀` and `φ` remain fixed. Finiteness and nonemptiness
of the allele set are explicit conditions of the source's finite-dimensional model.

Source: Conrad J. Burden and Robert C. Griffiths, "The stationary and quasi-stationary
properties of neutral multi-type branching process diffusions", Stochastic Models 39
(2023), 185–218, https://doi.org/10.1080/15326349.2022.2083167.
Numbering follows https://arxiv.org/abs/2107.13197v3: Section 2, Lemma 1, Section 5.1,
Theorem 1 and Remark 1 (Section 5). -/
theorem_wanted quasi_stationary_laplace_first_order (d : ℕ) (hd : 0 < d)
    (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin d)) (hP_irred : P.IsIrreducible)
    (π : Fin d → ℝ) (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hπP : π ᵥ* P = π)
    (x₀ : Fin d → ℝ) (hx₀_nonneg : ∀ i, 0 ≤ x₀ i) (hx₀_sum : ∑ i, x₀ i = 1)
    (μ : ℝ → ℝ → Measure (Fin d → ℝ))
    (hμ : ∀ θ, 0 < θ →
      SolvesForwardEquation (1 / 2) (-1 / 2) (mutationRateMatrix θ P) x₀ (μ θ))
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) (ζ : ℝ → ℝ)
    (hζ : ∀ θ, 0 < θ →
      Tendsto (fun t => survivalLaplace (μ θ t) φ) atTop (𝓝 (ζ θ))) :
    (fun θ => ζ θ - (∑ i, π i / (1 + φ i) -
        θ * ∑ i, ∑ j, π j * P j i * (1 + φ i) *
          (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 *
            (Real.log (1 + φ i) / φ i))) =o[𝓝[>] 0] fun θ => θ

end WantedExt.Biology.MultitypeBranchingQuasiStationaryWanted
