/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.FounderMutationSFS
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Founder mutations in the two-type tumour model: limit theorems

The two limit theorems of Tung and Durrett for the two-type model of
`Domains.Biology.CancerGenomics.FounderMutationSFS`: type-0 cells idealised as `V₀ e^{λ₀ t}`
for a fixed `V₀ > 0`, type-1 mutations at the points of a Poisson process of intensity
`u₁ V₀ e^{λ₀ s}` (`mutationTime`), and type-1 families that are birth–death processes with birth
rate `1` and death rate `1 - λ₁` (`typeOneSize`), with `0 < λ₀ < λ₁ ≤ 1`, `α = λ₀ / λ₁` and
`λ₀`, `λ₁` written `l₀`, `l₁`.

* `tendsto_typeOneSize` (Theorem 1): `e^{-λ₁ (t - s_{1/2})} Z₁*(t)` converges in distribution to
  the sum `V̄₁` of the points of a Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = c_α V₀ x^{-α}`,
  encoded as `founderSum (c_α V₀) α` under `arrivalLaw`.
* `lintegral_founderCount` (Eq. (4)): the expected number of those points that are at least `f`
  times their sum is `SFS_{1A}(f) = sin (π α) / (π α) · (1 / f - 1)^α`.

The constants, the algebra of Theorem 1, the scale invariance of the count, the integral form of
`SFS_{1A}` and the deterministic `1 / f` laws of Theorems 2 and 3 are proved in
`Domains.Biology.CancerGenomics.FounderMutationSFS`.

## References

* H.-R. Tung, R. Durrett, *Signatures of neutral evolution in exponentially growing tumors: A
  theoretical perspective*, PLoS Comput. Biol. 17 (2021) e1008701,
  <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140: Limit theorems (Eq. (3),
  Theorem 1), Site frequency spectrum (Eq. (4)).
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology ENNReal BoundedContinuousFunction

namespace WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

open Domains.Biology.CancerGenomics.FounderMutationSFS

/-- **Limit of the type-1 population (Theorem 1).** Let `0 < l₀ < l₁ ≤ 1`, `0 < u₁` and
`0 < V₀`, let `s_{1/2} = medianSuccessTime l₀ l₁ u₁` and `α = l₀ / l₁`. Under `twoTypeLaw`, the
scaled type-1 population `e^{-l₁ (t - s_{1/2})} Z₁*(t)` (`typeOneSize l₀ l₁ u₁ V₀ t`) converges
in distribution, as `t → ∞`, to `founderSum (c_α V₀) α` under `arrivalLaw`, the sum of the points
of a Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = c_α V₀ x^{-α}`, where
`c_α = founderTailConst l₀ l₁ = α l₀ l₁^{-α} Γ(α)` does not involve `u₁`: for every bounded
continuous `g : ℝ → ℝ` the expectations of `g` converge. The value `V₀` is fixed, so the
statement is the one conditional on `V₀`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems,
Theorem 1, Eq. (3) and the display after Theorem 1. -/
public theorem_wanted tendsto_typeOneSize {l₀ l₁ u₁ V₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁)
    (hl₁ : l₁ ≤ 1) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ p, g (exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) *
        typeOneSize l₀ l₁ u₁ V₀ t p) ∂twoTypeLaw) atTop
      (𝓝 (∫ e, g (founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁) e) ∂arrivalLaw))

/-- **Expected number of founder mutations (Eq. (4)).** Let `0 < α < 1`, `0 < C` and
`0 < f < 1`. Under `arrivalLaw`, the expected number of points `ξ_j = founderPoint C α e j` of
the Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = C x^{-α}` that are at least `f` times their sum
(`founderCount C α f`) is `SFS_{1A}(f) = founderSFS α f = sin (π α) / (π α) · (1 / f - 1)^α`.
With `C = c_α V₀` these are the type-1 families of Theorem 1, each founded by one advantageous
(type 1A) mutation, and the count is the number of type 1A mutations with frequency at least `f`
in the type-1 population.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum,
Eq. (4). -/
public theorem_wanted lintegral_founderCount {α C f : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (hf₀ : 0 < f) (hf₁ : f < 1) :
    ∫⁻ e, (founderCount C α f e : ℝ≥0∞) ∂arrivalLaw = ENNReal.ofReal (founderSFS α f)

end WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted
