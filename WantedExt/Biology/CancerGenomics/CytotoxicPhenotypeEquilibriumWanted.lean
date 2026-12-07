/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium

/-!
# Long-time behaviour of the phenotype-structured model under a constant cytotoxic drug

Cancer cells are structured by the rescaled expression level `x ∈ ℝ` of a gene controlling drug
resistance (`x = 1`) and proliferative potential (`x = 0`). Under a cytotoxic drug at constant
concentration `C ≥ 0` the density `n(x, t) ≥ 0` solves

$$\partial_t n = \beta\,\partial_{xx} n + \big(\gamma - \eta x^2 - d\rho(t) - C (x - 1)^2\big) n,
  \qquad \rho(t) = \int_{\mathbb R} n(x, t)\,dx,$$

in the sense of
`Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium.IsSolution`, with `β > 0`,
`γ > 0`, `η > 0` and `d > 0`, and an initial datum `n₀ ∈ L¹ ∩ L^∞(ℝ)` with `n₀ ≥ 0` almost
everywhere and `n₀ > 0` almost everywhere on a compact set `Ω` of positive Lebesgue measure. With
`γ_C = γ - η C / (η + C)` and `η_C = η + C`, the total number of cells tends to `0` when
`γ_C ≤ (β η_C)^{1/2}`; when `γ_C > (β η_C)^{1/2}` it tends to
`ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`, and the mean phenotype and the phenotypic variance tend to
`x̄_C = C / (η + C)` and `(β / η_C)^{1/2}`, the mean and variance of the Gaussian equilibrium
`n̄_C`. That `n̄_C` is then the unique nonnegative equilibrium that is not identically zero is
proved in `Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium`
(`eq_equilibriumDensity_of_isEquilibrium`, `exists_isEquilibrium_iff`).
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumWanted

open MeasureTheory Filter Topology Real
open Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium

/-- **Long-time behaviour of the phenotype-structured model under a constant cytotoxic dose.**
Let `β > 0`, `γ > 0`, `η > 0`, `d > 0` and `C ≥ 0`. Let `n₀ : ℝ → ℝ` be integrable and
essentially bounded (`MemLp n₀ 1` and `MemLp n₀ ⊤`), with `n₀ ≥ 0` almost everywhere, and let
`Ω ⊆ ℝ` be a compact set of positive Lebesgue measure on which `n₀ > 0` almost everywhere. Let
`n` be a solution of the model with initial datum `n₀` in the sense of `IsSolution β γ η d C n₀`,
and write `ρ(t)`, `μ(t)` and `σ²(t)` for the total number, mean phenotype and phenotypic variance
of `x ↦ n(x, t)`. With `γ_C = γ - η C / (η + C)` and `η_C = η + C`:

* if `γ_C ≤ (β η_C)^{1/2}`, then `ρ(t) → 0` as `t → ∞`;
* if `γ_C > (β η_C)^{1/2}`, then, as `t → ∞`, `ρ(t) → ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`,
  `μ(t) → x̄_C = C / (η + C)` and `σ²(t) → (β / η_C)^{1/2}`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 1, Eqs. (9)–(12) (the case `C = 0`), and
Theorem 2, Eqs. (13)–(18) (the case `C > 0`); Appendix 1, Lemma 2, Eq. (23); model and data,
Methods, Eqs. (1)–(7). https://doi.org/10.1186/s13062-016-0143-4 -/
public theorem_wanted tendsto_of_isSolution {β γ η d C : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hd : 0 < d) (hC : 0 ≤ C) {n₀ : ℝ → ℝ} (h₀ : MemLp n₀ 1) (h₀' : MemLp n₀ ⊤)
    (h₀nn : ∀ᵐ x, 0 ≤ n₀ x) {Ω : Set ℝ} (hΩ : IsCompact Ω) (hΩpos : 0 < volume Ω)
    (h₀pos : ∀ᵐ x ∂volume.restrict Ω, 0 < n₀ x) {n : ℝ → ℝ → ℝ}
    (hn : IsSolution β γ η d C n₀ n) :
    (effectiveMaxFitness γ η C ≤ √(β * effectiveGradient η C) →
      Tendsto (fun t => totalNumber (fun x => n x t)) atTop (𝓝 0)) ∧
    (√(β * effectiveGradient η C) < effectiveMaxFitness γ η C →
      Tendsto (fun t => totalNumber (fun x => n x t)) atTop
          (𝓝 (equilibriumSize β γ η d C)) ∧
        Tendsto (fun t => meanPhenotype (fun x => n x t)) atTop (𝓝 (selectedPhenotype η C)) ∧
        Tendsto (fun t => phenotypeVariance (fun x => n x t)) atTop
          (𝓝 (equilibriumVariance β η C)))

end WantedExt.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumWanted
