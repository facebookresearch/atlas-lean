/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

@[expose] public section

namespace WantedExt.Biology.TwoDoseMeaslesThresholdWanted

open Filter Topology

/-- Coordinates `(S, V₁, V₂, E, I)`, with the sup norm. -/
abbrev State := Fin 5 → ℝ

/-- Parameters `N, μ, η, ρ, σ, ω, β, α, γ, δ` of the two-dose SVEIR model: population size,
birth and death rate, first-dose rate, waning of first-dose protection, second-dose rate,
second-dose transfer to immunity, and the transmission, progression, recovery and disease-death
rates. -/
structure Params where
  N : ℝ
  μ : ℝ
  η : ℝ
  ρ : ℝ
  σ : ℝ
  ω : ℝ
  β : ℝ
  α : ℝ
  γ : ℝ
  δ : ℝ

namespace Params

/-- The standing assumptions `N, μ, η, σ, ω, β, α, γ > 0` and `ρ, δ ≥ 0`. -/
structure Admissible (P : Params) : Prop where
  N_pos : 0 < P.N
  μ_pos : 0 < P.μ
  η_pos : 0 < P.η
  ρ_nonneg : 0 ≤ P.ρ
  σ_pos : 0 < P.σ
  ω_pos : 0 < P.ω
  β_pos : 0 < P.β
  α_pos : 0 < P.α
  γ_pos : 0 < P.γ
  δ_nonneg : 0 ≤ P.δ

/-- The closed feasible region `{x = (S, V₁, V₂, E, I) : 0 ≤ xᵢ for all i, S + V₁ + V₂ + E + I ≤ N}`
of the five-compartment subsystem. -/
def feasible (P : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 ≤ P.N}

/-- The vector field `S' = μN − βSI − (η+μ)S + ρV₁`, `V₁' = ηS − (ρ+σ+μ)V₁`,
`V₂' = σV₁ − (ω+μ)V₂`, `E' = βSI − (α+μ)E`, `I' = αE − (γ+δ+μ)I`; recovery is decoupled. -/
noncomputable def field (P : Params) (x : State) : State :=
  ![P.μ * P.N - P.β * x 0 * x 4 - (P.η + P.μ) * x 0 + P.ρ * x 1,
    P.η * x 0 - (P.ρ + P.σ + P.μ) * x 1,
    P.σ * x 1 - (P.ω + P.μ) * x 2,
    P.β * x 0 * x 4 - (P.α + P.μ) * x 3,
    P.α * x 3 - (P.γ + P.δ + P.μ) * x 4]

/-- The denominator `D = (η+μ)(ρ+σ+μ) − ρη` of the disease-free equilibrium. -/
noncomputable def D (P : Params) : ℝ :=
  (P.η + P.μ) * (P.ρ + P.σ + P.μ) - P.ρ * P.η

/-- The disease-free state `(μN(ρ+σ+μ)/D, μηN/D, μησN/((ω+μ)D), 0, 0)`. -/
noncomputable def diseaseFree (P : Params) : State :=
  ![P.μ * P.N * (P.ρ + P.σ + P.μ) / P.D,
    P.μ * P.η * P.N / P.D,
    P.μ * P.η * P.σ * P.N / ((P.ω + P.μ) * P.D), 0, 0]

/-- New-infection matrix `[[0, βS⁰], [0, 0]]` in the order `(E, I)`, where `S⁰` is the
susceptible coordinate of the disease-free state. -/
noncomputable def F (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, P.β * P.diseaseFree 0; 0, 0]

/-- Transition matrix `[[α+μ, 0], [−α, γ+δ+μ]]` in the order `(E, I)`. -/
noncomputable def V (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.α + P.μ, 0; -P.α, P.γ + P.δ + P.μ]

/-- The library's spectral-radius reproduction number for this model. -/
noncomputable def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.F P.V

/-- Normalized sensitivity of `R₀` along a parameter variation. -/
noncomputable def sensitivityIndex (P : Params) (p : ℝ) (vary : ℝ → Params) : ℝ :=
  p / P.R0 * deriv (fun q => (vary q).R0) p

end Params

/-- Fitted Bangladesh parameters from Kuddus, Mohiuddin and Rahman (2021), Table 1. -/
noncomputable def bangladesh : Params where
  N := 163046161
  μ := 1 / 70
  η := 0.94
  ρ := 0.6
  σ := 0.93
  ω := 0.8
  β := 7.45 / 10000000
  α := 0.018
  γ := 0.6
  δ := 0.125

theorem bangladesh_admissible : bangladesh.Admissible := by
  constructor <;> norm_num [bangladesh]

/-- **Disease-free threshold for the two-dose SVEIR measles model.** The disease-free
state is the unique equilibrium with no exposed or infectious individuals, and its
next-generation spectral radius has the displayed formula. It is locally asymptotically
stable for `R₀ < 1` and unstable for `R₀ > 1`, relative to the closed feasible region.
Solution existence and forward feasibility are included; stability quantifies over finite
solution segments, attraction over global solutions, and instability over finite segments
escaping a fixed neighbourhood. No conclusion is asserted at `R₀ = 1`.
Increasing the first-dose rate lowers `S⁰` and `R₀`; increasing the second-dose rate does
so when first-dose protection wanes. The second-dose derivative and the normalized
transmission sensitivity are also stated. At the Table 1 fitted parameters for Bangladesh
(2000–2019), `2.2 < R₀ < 2.25`; the transmission sensitivity is `1` and largest in
absolute value among `β, α, ρ, η, σ, γ, δ`, with the first-dose sensitivity second.
These bounds use the displayed formula rather than the source's inconsistent estimate.

Source: M. A. Kuddus, M. Mohiuddin and A. Rahman, "Mathematical analysis of a measles
transmission dynamics model in Bangladesh with double dose vaccination", Scientific
Reports 11 (2021), 16571, Eqs. (2)–(13), Results, Lemma 1, Table 1 and sensitivity analysis.
https://doi.org/10.1038/s41598-021-95913-8 -/
theorem_wanted diseaseFree_threshold (P : Params) (hP : P.Admissible) :
    0 < P.D ∧
    P.D = P.η * (P.σ + P.μ) + P.μ * (P.ρ + P.σ + P.μ) ∧
    P.diseaseFree ∈ P.feasible ∧ P.field P.diseaseFree = 0 ∧
    (∀ e : State, e ∈ P.feasible → e 3 = 0 → e 4 = 0 → P.field e = 0 →
      e = P.diseaseFree) ∧
    (∀ i j, 0 ≤ P.F i j) ∧ P.V.IsNonsingularMMatrix ∧
    P.R0 = P.α * P.β * P.diseaseFree 0 / ((P.α + P.μ) * (P.γ + P.δ + P.μ)) ∧
    P.R0 = P.α * P.β * P.μ * P.N * (P.ρ + P.σ + P.μ) /
      ((P.α + P.μ) * (P.γ + P.δ + P.μ) * P.D) ∧
    (∀ x₀ ∈ P.feasible, ∃ x : ℝ → State, x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → x t ∈ P.feasible) ∧
    (P.R0 < 1 →
      (∀ ε > 0, ∃ r > 0, ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → State,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Icc 0 T) →
        x 0 ∈ P.feasible → ‖x 0 - P.diseaseFree‖ < r →
        ∀ t ∈ Set.Icc 0 T, ‖x t - P.diseaseFree‖ < ε) ∧
      (∃ r > 0, ∀ x : ℝ → State,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
        x 0 ∈ P.feasible → ‖x 0 - P.diseaseFree‖ < r →
        Tendsto x atTop (𝓝 P.diseaseFree))) ∧
    (1 < P.R0 → ∃ ε > 0, ∀ r > 0, ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → State,
      IsIntegralCurveOn x (fun _ => P.field) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ P.feasible) ∧
      ‖x 0 - P.diseaseFree‖ < r ∧ ε ≤ ‖x T - P.diseaseFree‖) ∧
    (∀ η' : ℝ, P.η < η' →
      ({P with η := η'}).diseaseFree 0 < P.diseaseFree 0 ∧
      ({P with η := η'}).R0 < P.R0) ∧
    (0 < P.ρ → ∀ σ' : ℝ, P.σ < σ' →
      ({P with σ := σ'}).diseaseFree 0 < P.diseaseFree 0 ∧
      ({P with σ := σ'}).R0 < P.R0) ∧
    HasDerivAt (fun σ : ℝ => ({P with σ := σ}).diseaseFree 0)
      (-(P.μ * P.N * P.ρ * P.η) / P.D ^ 2) P.σ ∧
    HasDerivAt (fun β : ℝ => ({P with β := β}).R0) (P.R0 / P.β) P.β ∧
    P.β / P.R0 * deriv (fun β : ℝ => ({P with β := β}).R0) P.β = 1 ∧
    (2.2 < bangladesh.R0 ∧ bangladesh.R0 < 2.25) ∧
    (let B := bangladesh
     let χβ := B.sensitivityIndex B.β (fun β => {B with β := β})
     let χα := B.sensitivityIndex B.α (fun α => {B with α := α})
     let χρ := B.sensitivityIndex B.ρ (fun ρ => {B with ρ := ρ})
     let χη := B.sensitivityIndex B.η (fun η => {B with η := η})
     let χσ := B.sensitivityIndex B.σ (fun σ => {B with σ := σ})
     let χγ := B.sensitivityIndex B.γ (fun γ => {B with γ := γ})
     let χδ := B.sensitivityIndex B.δ (fun δ => {B with δ := δ})
     χβ = 1 ∧
     |χα| < |χβ| ∧ |χρ| < |χβ| ∧ |χη| < |χβ| ∧
     |χσ| < |χβ| ∧ |χγ| < |χβ| ∧ |χδ| < |χβ| ∧
     |χα| < |χη| ∧ |χρ| < |χη| ∧ |χσ| < |χη| ∧
     |χγ| < |χη| ∧ |χδ| < |χη|)

end WantedExt.Biology.TwoDoseMeaslesThresholdWanted
