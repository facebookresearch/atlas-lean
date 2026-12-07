/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIS
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace WantedExt.Biology.SimplicialContagionWanted

open Set Filter
open scoped BigOperators Topology

/-- The incident `ω`-simplices have `ω + 1` vertices. Mathlib omits the empty face. -/
noncomputable def incidentSimplices {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (ω : ℕ) (i : Fin N) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter (fun σ => σ ∈ K ∧ σ.card = ω + 1 ∧ i ∈ σ)

/-- The generalized degree counts incident simplices of the specified dimension. -/
noncomputable def generalizedDegree {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (ω : ℕ) (i : Fin N) : ℕ :=
  (incidentSimplices K ω i).card

/-- The average generalized degree over the `N` vertices. -/
noncomputable def averageDegree {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (ω : ℕ) : ℝ :=
  (∑ i : Fin N, (generalizedDegree K ω i : ℝ)) / N

/-- The probability that the vertex `i` is infected through the face `σ`: `β (σ.card - 1)`,
that is `β_ω` for the dimension `ω = σ.card - 1` of `σ`, when `σ ∈ K`, `2 ≤ σ.card ≤ D + 1`,
`i ∈ σ`, `i` is susceptible and every other vertex of `σ` is infectious, and `0` otherwise.
This is a channel probability, rather than the combined probability of all channels. -/
noncomputable def infectionProbability {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (β : ℕ → ℝ) (x : Fin N → Bool) (i : Fin N) (σ : Finset (Fin N)) : ℝ := by
  classical
  exact if σ ∈ K ∧ 2 ≤ σ.card ∧ σ.card ≤ D + 1 ∧ i ∈ σ ∧ x i = false ∧
      (∀ j ∈ σ.erase i, x j = true) then β (σ.card - 1) else 0

/-- Infectious vertices recover to susceptibility with probability `μ`. -/
noncomputable def recoveryProbability {N : ℕ} (μ : ℝ) (x : Fin N → Bool)
    (i : Fin N) : ℝ :=
  if x i then μ else 0

/-- The empirical infectious density of a binary configuration. -/
noncomputable def density {N : ℕ} (x : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, if x i then (1 : ℝ) else 0) / N

/-- The additive infection/recovery balance used in the continuous-time mean-field closure:
the average over the `N` vertices `i` of
`(∑_σ infectionProbability K D β x i σ) - recoveryProbability μ x i`, with `σ` running over
all faces. -/
noncomputable def microscopicDrift {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (β : ℕ → ℝ) (μ : ℝ) (x : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, ((∑ σ : Finset (Fin N), infectionProbability K D β x i σ) -
    recoveryProbability μ x i)) / N

/-- The homogeneous mean-field vector field `r ↦ -μ r + ∑_{ω=1}^{D} β_ω ⟨k_ω⟩ r^ω (1 - r)`,
where `β_ω = β ω` and `⟨k_ω⟩ = averageDegree K ω`. -/
noncomputable def meanField {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (β : ℕ → ℝ) (μ r : ℝ) : ℝ :=
  -μ * r + ∑ ω ∈ Finset.Icc 1 D, β ω * averageDegree K ω * r ^ ω * (1 - r)

/-- **Simplicial contagion and its homogeneous mean-field equation.** On a complex with
`N` vertices, `1 ≤ D ≤ N - 1`, `β₁, …, β_D ∈ [0, 1]` and `μ ∈ (0, 1]`, the channels are
`infectionProbability` and `recoveryProbability`. All nonempty faces are retained, so
infectious subsets also transmit through their positive-dimensional faces; at `D = 2`,
`β 1` and `β 2` are the usual `β` and `β_Δ`.

The homogeneous independence closure is the product Bernoulli law `hmixing` with common
infectious marginal `ρ(t)`. Its expected empirical density is `ρ(t)`. The first-moment
balance `hbalance`, using the additive channel parameters in the source's continuous-time
mean-field approximation, gives
`ρ' = -μρ + ∑ ω ∈ Icc 1 D, β ω ⟨k_ω⟩ ρ^ω (1 - ρ)`.
This closure concerns the averaged density, not differentiability of binary sample paths.

For `D = 1` only edges transmit and the density solves the existing SIS system with
population `1` and effective transmission `a = β₁⟨k₁⟩`. The equilibria are `0` and
`1 - μ/a` when `a ≠ 0`; the latter is positive and physically admissible precisely above
`a/μ = 1`. The disease-free slope changes sign at this threshold, and the endemic branch
approaches zero continuously from above. The nonzero denominator and admissibility
conditions make explicit the conditions implicit in the source's equilibrium formula.

Source: I. Iacopini, G. Petri, A. Barrat and V. Latora, "Simplicial models of social
contagion", Nature Communications 10 (2019), Results ("The contagion model", "Mean field
approach"), Eq. (1), https://doi.org/10.1038/s41467-019-10431-6. -/
theorem_wanted mean_field_equation {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N - 1) (hN : 0 < N)
    (β : ℕ → ℝ) (hβ : ∀ ω ∈ Finset.Icc 1 D, β ω ∈ Icc 0 1)
    (μ : ℝ) (hμ : μ ∈ Ioc 0 1)
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin N → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin N → Bool,
      law t x = ∏ i : Fin N, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t →
      HasDerivAt ρ (∑ x : Fin N → Bool, law t x * microscopicDrift K D β μ x) t) :
    (∀ t, 0 ≤ t → (∑ x : Fin N → Bool, law t x * density x) = ρ t) ∧
    (∀ t, 0 ≤ t → HasDerivAt ρ
      (-μ * ρ t + ∑ ω ∈ Finset.Icc 1 D,
        β ω * averageDegree K ω * ρ t ^ ω * (1 - ρ t)) t) ∧
    (D = 1 →
      let a := β 1 * averageDegree K 1
      MathlibExt.Biology.Epidemiology.SIS.IsSolution a μ 1 (fun t => 1 - ρ t) ρ ∧
      meanField K 1 β μ 0 = 0 ∧
      (a ≠ 0 → ∀ r : ℝ, meanField K 1 β μ r = 0 ↔ r = 0 ∨ r = 1 - μ / a) ∧
      (∀ r ∈ Ioc 0 1, meanField K 1 β μ r = 0 ↔ μ < a ∧ r = 1 - μ / a) ∧
      HasDerivAt (meanField K 1 β μ) (a - μ) 0 ∧
      (0 < a - μ ↔ 1 < a / μ) ∧
      (a - μ = 0 ↔ a / μ = 1) ∧
      Tendsto (fun b : ℝ => 1 - μ / b) (𝓝[>] μ) (𝓝 0))

end WantedExt.Biology.SimplicialContagionWanted
