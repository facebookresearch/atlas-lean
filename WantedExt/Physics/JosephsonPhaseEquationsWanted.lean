/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Phase equations of the two-amplitude Josephson junction model -/

open Set Complex

namespace WantedExt.Physics

/-- Let `ħ > 0`, `K : ℝ`, let `I` be an interval of `ℝ` with nonempty interior, and let
`U₁, U₂ : ℝ → ℝ` be continuous on `I`. Let `ρ₁, ρ₂` be positive on `I` and `θ₁, θ₂` be real,
all continuously differentiable on `I` (derivatives within `I`), and put
`ψⱼ t = √(ρⱼ t) * exp (i * θⱼ t)` and `δ t = θ₂ t - θ₁ t`. Then, on `I`,
`i ħ ψ₁' = U₁ ψ₁ + K ψ₂` and `i ħ ψ₂' = U₂ ψ₂ + K ψ₁` hold if and only if, on `I`,
`ρ₁' = (2 K / ħ) √(ρ₁ ρ₂) sin δ`, `ρ₂' = -(2 K / ħ) √(ρ₁ ρ₂) sin δ`,
`θ₁' = -U₁ / ħ - (K / ħ) √(ρ₂ / ρ₁) cos δ` and
`θ₂' = -U₂ / ħ - (K / ħ) √(ρ₁ / ρ₂) cos δ`. In that case `ρ₁ + ρ₂` is constant on `I`, and
`δ' = (U₁ - U₂) / ħ + (K / ħ) (√(ρ₂ / ρ₁) - √(ρ₁ / ρ₂)) cos δ`, so `δ' = (U₁ - U₂) / ħ` wherever
`ρ₁ = ρ₂`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, Section 21-9, Eqs. (21.42) and (21.43). -/
public theorem_wanted josephson_phase_equations {ħ K : ℝ} (hħ : 0 < ħ) (I : Set ℝ)
    (hI : I.OrdConnected) (hI' : (interior I).Nonempty) (U₁ U₂ : ℝ → ℝ)
    (hU₁ : ContinuousOn U₁ I) (hU₂ : ContinuousOn U₂ I) (ρ₁ ρ₂ θ₁ θ₂ : ℝ → ℝ)
    (hρ₁ : ContDiffOn ℝ 1 ρ₁ I) (hρ₂ : ContDiffOn ℝ 1 ρ₂ I) (hθ₁ : ContDiffOn ℝ 1 θ₁ I)
    (hθ₂ : ContDiffOn ℝ 1 θ₂ I) (hpos₁ : ∀ t ∈ I, 0 < ρ₁ t) (hpos₂ : ∀ t ∈ I, 0 < ρ₂ t) :
    let ψ₁ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₁ t)) * exp (↑(θ₁ t) * Complex.I)
    let ψ₂ : ℝ → ℂ := fun t => ↑(Real.sqrt (ρ₂ t)) * exp (↑(θ₂ t) * Complex.I)
    let δ : ℝ → ℝ := fun t => θ₂ t - θ₁ t
    ((∀ t ∈ I, Complex.I * ↑ħ * derivWithin ψ₁ I t = ↑(U₁ t) * ψ₁ t + ↑K * ψ₂ t ∧
        Complex.I * ↑ħ * derivWithin ψ₂ I t = ↑(U₂ t) * ψ₂ t + ↑K * ψ₁ t) ↔
      ∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) ∧
    ((∀ t ∈ I, derivWithin ρ₁ I t = 2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t) ∧
        derivWithin ρ₂ I t = -(2 * K / ħ * Real.sqrt (ρ₁ t * ρ₂ t) * Real.sin (δ t)) ∧
        derivWithin θ₁ I t = -U₁ t / ħ - K / ħ * Real.sqrt (ρ₂ t / ρ₁ t) * Real.cos (δ t) ∧
        derivWithin θ₂ I t = -U₂ t / ħ - K / ħ * Real.sqrt (ρ₁ t / ρ₂ t) * Real.cos (δ t)) →
      (∃ c : ℝ, ∀ t ∈ I, ρ₁ t + ρ₂ t = c) ∧
      ∀ t ∈ I, derivWithin δ I t = (U₁ t - U₂ t) / ħ +
          K / ħ * (Real.sqrt (ρ₂ t / ρ₁ t) - Real.sqrt (ρ₁ t / ρ₂ t)) * Real.cos (δ t) ∧
        (ρ₁ t = ρ₂ t → derivWithin δ I t = (U₁ t - U₂ t) / ħ))

end WantedExt.Physics
