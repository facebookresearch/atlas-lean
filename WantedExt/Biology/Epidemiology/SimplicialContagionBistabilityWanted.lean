/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SimplicialContagion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Bistability and the discontinuous transition of simplicial contagion

The mean-field equation of the simplicial contagion model is
`Domains.Biology.Epidemiology.SimplicialContagion` (`meanField`, `mean_field_equation`). For the
model of order `2`, with recovery probability `μ > 0`, rescaled infectivities
`λ = β₁ ⟨k₁⟩ / μ` and `λ_Δ = β₂ ⟨k₂⟩ / μ`, and time measured in units of `1 / μ`, the density
of infectious vertices obeys `ρ' = -ρ + λ ρ (1 - ρ) + λ_Δ ρ² (1 - ρ)` (`rescaledField`). This
module records the phase diagram of that equation on `[0, 1]`: a continuous transition at
`λ = 1` when `λ_Δ ≤ 1`, and a discontinuous transition at `λ_c = 2 √λ_Δ - λ_Δ` with a bistable
region `λ_c < λ < 1` when `λ_Δ > 1`.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.SimplicialContagionBistabilityWanted

open Filter Set
open scoped Topology
open WantedExt.Biology.SimplicialContagionWanted

/-- The rescaled mean-field vector field of simplicial contagion of order `2`,
`-ρ + λ ρ (1 - ρ) + λ_Δ ρ² (1 - ρ)`, for rescaled infectivities `λ = lam` and
`λ_Δ = lamT`. -/
def rescaledField (lam lamT ρ : ℝ) : ℝ :=
  -ρ + lam * ρ * (1 - ρ) + lamT * ρ ^ 2 * (1 - ρ)

/-- The discriminant `(λ - λ_Δ)² - 4 λ_Δ (1 - λ)` of the quadratic
`λ_Δ ρ² + (λ - λ_Δ) ρ + 1 - λ`. -/
def discriminant (lam lamT : ℝ) : ℝ :=
  (lam - lamT) ^ 2 - 4 * lamT * (1 - lam)

/-- The larger candidate steady state
`ρ⁺ = (λ_Δ - λ + √((λ - λ_Δ)² - 4 λ_Δ (1 - λ))) / (2 λ_Δ)`, where `√` is the real square root
(`0` on negative numbers). -/
def rootPlus (lam lamT : ℝ) : ℝ :=
  (lamT - lam + Real.sqrt (discriminant lam lamT)) / (2 * lamT)

/-- The smaller candidate steady state
`ρ⁻ = (λ_Δ - λ - √((λ - λ_Δ)² - 4 λ_Δ (1 - λ))) / (2 λ_Δ)`, where `√` is the real square root
(`0` on negative numbers). -/
def rootMinus (lam lamT : ℝ) : ℝ :=
  (lamT - lam - Real.sqrt (discriminant lam lamT)) / (2 * lamT)

/-- The critical link infectivity `λ_c = 2 √λ_Δ - λ_Δ` of the discontinuous transition. -/
def criticalInfectivity (lamT : ℝ) : ℝ :=
  2 * Real.sqrt lamT - lamT

/-- `ρ` solves the rescaled mean-field equation `ρ' = rescaledField λ λ_Δ ρ` on `[0, ∞)`: it is
continuous on `[0, ∞)` and, at every time `t > 0`, has derivative
`rescaledField λ λ_Δ (ρ t)`. -/
def IsSolution (lam lamT : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Ici 0) ∧ ∀ t : ℝ, 0 < t → HasDerivAt ρ (rescaledField lam lamT (ρ t)) t

/-- **Bistability and discontinuous transition in simplicial contagion** (Iacopini, Petri,
Barrat and Latora, mean-field approach). For the simplicial contagion model of order `2`, the
mean-field vector field is `μ` times the rescaled field: for every simplicial complex `K` on
`N` vertices, all infection probabilities `β`, every `μ > 0` and every `r`,
`meanField K 2 β μ r = μ (-r + λ r (1 - r) + λ_Δ r² (1 - r))` with `λ = β₁ ⟨k₁⟩ / μ` and
`λ_Δ = β₂ ⟨k₂⟩ / μ`, the average generalized degrees `⟨k_ω⟩` being `averageDegree K ω`.

Let `λ ≥ 0` and `λ_Δ > 0`, write `f(ρ) = -ρ + λ ρ (1 - ρ) + λ_Δ ρ² (1 - ρ)`, and let `ρ⁺`, `ρ⁻`
be as in `rootPlus` and `rootMinus`, with discriminant `D = (λ - λ_Δ)² - 4 λ_Δ (1 - λ)`.
Stability of a steady state is stated through the sign of the derivative `f'` there: negative
for stable, positive for unstable. Solutions are those of `IsSolution`. Then:

* if `D ≥ 0`, then `f(ρ) = -λ_Δ ρ (ρ - ρ⁺)(ρ - ρ⁻)` for every real `ρ`, and `ρ⁺` and `ρ⁻` are
  roots of `1 - λ (1 - ρ) - λ_Δ ρ (1 - ρ) = 0`;
* if `λ_Δ ≤ 1`: for `λ < 1`, `0` is the only steady state in `[0, 1]` and `f'(0) < 0`; for
  `λ > 1`, `f'(0) > 0`, `0 < ρ⁺ < 1`, `f(ρ⁺) = 0` and `f'(ρ⁺) < 0`; and `ρ⁺ → 0` as `λ`
  decreases to `1`, with `λ_Δ` fixed;
* if `λ_Δ > 1`, then `λ_c = 2 √λ_Δ - λ_Δ < 1`, and:
  - for `λ < λ_c`, `D < 0` and `0` is the only real steady state;
  - for `λ_c < λ < 1`, `0 < ρ⁻ < ρ⁺ < 1`, `f(ρ⁻) = f(ρ⁺) = 0`, `f'(0) < 0`, `f'(ρ⁺) < 0`
    and `f'(ρ⁻) > 0`, and every solution with `ρ(0) ∈ [0, ρ⁻)` tends to `0`, while every
    solution with `ρ(0) ∈ (ρ⁻, 1]` tends to `ρ⁺`;
  - for `λ > 1`, `ρ⁻ < 0 < ρ⁺ < 1`, `f'(0) > 0`, and every solution with `ρ(0) ∈ (0, 1]`
    tends to `ρ⁺`;
  - at `λ = λ_c` the discriminant vanishes and
    `ρ⁺ = ρ⁻ = (λ_Δ - λ_c) / (2 λ_Δ) > 0`, so the endemic branch appears with a jump.

Source: I. Iacopini, G. Petri, A. Barrat and V. Latora, "Simplicial models of social
contagion", Nature Communications 10 (2019), Results ("Mean field approach"), Eqs. (2)–(4),
https://doi.org/10.1038/s41467-019-10431-6. The source does not prove the bounds `ρ⁺ < 1` nor
the value of the discriminant and of `ρ^±` at `λ_c`; they follow from its Eq. (4). -/
theorem_wanted bistability_and_discontinuous_transition (lam lamT : ℝ) (hlam : 0 ≤ lam)
    (hlamT : 0 < lamT) :
    (∀ {N : ℕ} (K : AbstractSimplicialComplex (Fin N)) (β : ℕ → ℝ) (μ : ℝ), 0 < μ →
      ∀ r : ℝ, meanField K 2 β μ r =
        μ * rescaledField (β 1 * averageDegree K 1 / μ) (β 2 * averageDegree K 2 / μ) r) ∧
    (0 ≤ discriminant lam lamT →
      (∀ ρ : ℝ, rescaledField lam lamT ρ =
        -lamT * ρ * (ρ - rootPlus lam lamT) * (ρ - rootMinus lam lamT)) ∧
      ∀ ρ ∈ ({rootPlus lam lamT, rootMinus lam lamT} : Set ℝ),
        1 - lam * (1 - ρ) - lamT * ρ * (1 - ρ) = 0) ∧
    (lamT ≤ 1 →
      (lam < 1 →
        {ρ ∈ Icc (0 : ℝ) 1 | rescaledField lam lamT ρ = 0} = {0} ∧
        deriv (rescaledField lam lamT) 0 < 0) ∧
      (1 < lam →
        0 < deriv (rescaledField lam lamT) 0 ∧
        0 < rootPlus lam lamT ∧ rootPlus lam lamT < 1 ∧
        rescaledField lam lamT (rootPlus lam lamT) = 0 ∧
        deriv (rescaledField lam lamT) (rootPlus lam lamT) < 0) ∧
      Tendsto (fun l => rootPlus l lamT) (𝓝[>] 1) (𝓝 0)) ∧
    (1 < lamT →
      criticalInfectivity lamT < 1 ∧
      (lam < criticalInfectivity lamT →
        discriminant lam lamT < 0 ∧ {ρ : ℝ | rescaledField lam lamT ρ = 0} = {0}) ∧
      (criticalInfectivity lamT < lam → lam < 1 →
        0 < rootMinus lam lamT ∧ rootMinus lam lamT < rootPlus lam lamT ∧
        rootPlus lam lamT < 1 ∧
        rescaledField lam lamT (rootMinus lam lamT) = 0 ∧
        rescaledField lam lamT (rootPlus lam lamT) = 0 ∧
        deriv (rescaledField lam lamT) 0 < 0 ∧
        deriv (rescaledField lam lamT) (rootPlus lam lamT) < 0 ∧
        0 < deriv (rescaledField lam lamT) (rootMinus lam lamT) ∧
        ∀ ρ : ℝ → ℝ, IsSolution lam lamT ρ →
          (ρ 0 ∈ Ico 0 (rootMinus lam lamT) → Tendsto ρ atTop (𝓝 0)) ∧
          (ρ 0 ∈ Ioc (rootMinus lam lamT) 1 → Tendsto ρ atTop (𝓝 (rootPlus lam lamT)))) ∧
      (1 < lam →
        rootMinus lam lamT < 0 ∧ 0 < rootPlus lam lamT ∧ rootPlus lam lamT < 1 ∧
        0 < deriv (rescaledField lam lamT) 0 ∧
        ∀ ρ : ℝ → ℝ, IsSolution lam lamT ρ → ρ 0 ∈ Ioc 0 1 →
          Tendsto ρ atTop (𝓝 (rootPlus lam lamT))) ∧
      discriminant (criticalInfectivity lamT) lamT = 0 ∧
      rootPlus (criticalInfectivity lamT) lamT = rootMinus (criticalInfectivity lamT) lamT ∧
      rootPlus (criticalInfectivity lamT) lamT =
        (lamT - criticalInfectivity lamT) / (2 * lamT) ∧
      0 < (lamT - criticalInfectivity lamT) / (2 * lamT))

end WantedExt.Biology.Epidemiology.SimplicialContagionBistabilityWanted
