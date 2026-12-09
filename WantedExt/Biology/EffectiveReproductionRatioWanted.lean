/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation

/-! # Effective reproduction ratio with time-dependent interventions -/

@[expose] public section

namespace WantedExt.Biology.EffectiveReproductionRatioWanted

open scoped Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- **Effective daily reproduction ratio with time-dependent interventions.**
For each nonnegative time, the displayed daily ratio is the next-generation spectral
radius of the transmitting compartments `(E, I, A)` at disease-free susceptibility
`S₀`, with contact and symptomatic diagnosis rates frozen at that time. The matrices
`F` and `V` are the new-infection and transition Jacobians in this compartment order.
The ratio is less than one exactly when the frozen linearization `F - V` is Hurwitz,
the linear decline threshold for this subsystem.

The contact and diagnosis-delay intervention formulas are hypotheses, with `cb < c₀` and
`δI₀ < δIf`. The parameters satisfy `β ∈ [0, 1]`, `q ∈ [0, 1)`, `θ ≥ 0`, `ϱ ∈ [0, 1]`,
`σ > 0`, `α ≥ 0`, `γI > 0` and `γA > 0`, with `S₀ ≥ 0`, `0 ≤ c t` and `0 < δI t` for
`t ≥ 0`. The pointwise result needs no sign assumptions on the intervention speeds `r₁`
and `r₂`. Quarantine and hospital compartments do not transmit in this model.

Source: B. Tang, N. L. Bragazzi, Q. Li, S. Tang, Y. Xiao and J. Wu,
"An updated estimation of the risk of transmission of the novel coronavirus
(2019-nCov)", Infectious Disease Modelling (2020), Methods,
"Time-dependent dynamic model", https://doi.org/10.1016/j.idm.2020.02.001,
PMCID PMC7029158. -/
public theorem_wanted effectiveDailyReproductionRatio
    (β q θ ϱ σ α γI γA c₀ cb r₁ r₂ δI₀ δIf S₀ : ℝ)
    (c δI : ℝ → ℝ)
    (hβ : β ∈ Set.Icc 0 1) (hq : q ∈ Set.Ico 0 1)
    (hθ : 0 ≤ θ) (hϱ : ϱ ∈ Set.Icc 0 1)
    (hσ : 0 < σ) (hα : 0 ≤ α) (hγI : 0 < γI) (hγA : 0 < γA)
    (hS₀ : 0 ≤ S₀) (hfloor : cb < c₀) (hdiagnosisIncrease : δI₀ < δIf)
    (hcontact : ∀ t : ℝ, 0 ≤ t →
      c t = (c₀ - cb) * Real.exp (-r₁ * t) + cb)
    (hdiagnosisDelay : ∀ t : ℝ, 0 ≤ t →
      (δI t)⁻¹ = (δI₀⁻¹ - δIf⁻¹) * Real.exp (-r₂ * t) + δIf⁻¹)
    (hcontactNonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ c t)
    (hdiagnosisPos : ∀ t : ℝ, 0 ≤ t → 0 < δI t) :
    let Rd : ℝ → ℝ := fun t =>
      (β * ϱ * c t * (1 - q) / (δI t + α + γI) +
        β * c t * θ * (1 - ϱ) * (1 - q) / γA) * S₀
    let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
      !![0, β * c t * (1 - q) * S₀, β * c t * (1 - q) * S₀ * θ;
         0, 0, 0;
         0, 0, 0]
    let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
      !![σ, 0, 0;
         -σ * ϱ, δI t + α + γI, 0;
         -σ * (1 - ϱ), 0, γA]
    ∀ t : ℝ, 0 ≤ t →
      R0 (F t) (V t) = Rd t ∧
        (Rd t < 1 ↔ (F t - V t).IsHurwitz)

end WantedExt.Biology.EffectiveReproductionRatioWanted
