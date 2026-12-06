/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Fringe visibility of two partially coherent beams -/

open MeasureTheory Complex

namespace WantedExt.Physics

/-- Let `E₁` and `E₂` be complex random variables with finite second moments on a probability space
`(Ω, P)`, standing for the two beam amplitudes at one point; the expectation `𝔼` is the ensemble
average with respect to `P`. Reading it as a time average along one realization needs an ergodicity
assumption, which the statement does not make. Put `I₁ = 𝔼 ‖E₁‖ ^ 2 > 0` and `I₂ = 𝔼 ‖E₂‖ ^ 2 > 0`,
the mutual coherence `Γ = 𝔼 (E₁ * conj E₂)` and `γ = Γ / √(I₁ * I₂)`. For a relative phase `φ : ℝ`
let `J φ = 𝔼 ‖E₁ + exp (i * φ) * E₂‖ ^ 2`, and let the fringe visibility be
`V = (max_φ J φ - min_φ J φ) / (max_φ J φ + min_φ J φ)`. Then:

1. `J φ = I₁ + I₂ + 2 * Re (exp (-(i * φ)) * Γ) =
   I₁ + I₂ + 2 * √(I₁ * I₂) * ‖γ‖ * cos (φ - arg γ)` for every `φ`;
2. `‖γ‖ ≤ 1`, with equality if and only if `E₂ = c * E₁` almost surely for a constant `c`;
   `γ = 0` exactly when `Γ = 0` (uncorrelated in the uncentred optical sense), and then
   `J φ = I₁ + I₂` for every `φ`; with the means `m₁ = 𝔼 E₁` and `m₂ = 𝔼 E₂`, if the centred
   covariance `Γ - m₁ * conj m₂` is zero, then `γ = 0` if and only if `m₁ = 0` or `m₂ = 0`;
3. `max_φ J φ = I₁ + I₂ + 2 * √(I₁ * I₂) * ‖γ‖` and `min_φ J φ = I₁ + I₂ - 2 * √(I₁ * I₂) * ‖γ‖`
   are attained, so `V = 2 * √(I₁ * I₂) * ‖γ‖ / (I₁ + I₂)`;
4. `V ≤ ‖γ‖`, with equality if and only if `I₁ = I₂` or `γ = 0`, and `V ≤ 2 * √r / (1 + r)` with
   `r = I₂ / I₁`, with equality when `‖γ‖ = 1`; for `‖γ‖ = 1` and `I₁ ≠ I₂` this gives `V < 1`.

In a two-slit pattern `φ` varies with position through the path difference; treating `γ` as constant
across the observed fringes assumes path differences much shorter than the coherence length.

Sources: F. Zernike, *The concept of degree of coherence and its application to optical problems*,
Physica 5 (1938), 785–795; R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on
Physics*, Volume I, New Millennium Edition, Sections 32-4 and 29-5. -/
public theorem_wanted fringe_visibility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E₁ E₂ : Ω → ℂ) (h₁ : MemLp E₁ 2 P) (h₂ : MemLp E₂ 2 P)
    (hI₁ : 0 < ∫ ω, ‖E₁ ω‖ ^ 2 ∂P) (hI₂ : 0 < ∫ ω, ‖E₂ ω‖ ^ 2 ∂P) :
    let I₁ : ℝ := ∫ ω, ‖E₁ ω‖ ^ 2 ∂P
    let I₂ : ℝ := ∫ ω, ‖E₂ ω‖ ^ 2 ∂P
    let Γ : ℂ := ∫ ω, E₁ ω * (starRingEnd ℂ) (E₂ ω) ∂P
    let γ : ℂ := Γ / ↑(Real.sqrt (I₁ * I₂))
    let m₁ : ℂ := ∫ ω, E₁ ω ∂P
    let m₂ : ℂ := ∫ ω, E₂ ω ∂P
    let J : ℝ → ℝ := fun φ => ∫ ω, ‖E₁ ω + exp (↑φ * I) * E₂ ω‖ ^ 2 ∂P
    let V : ℝ := ((⨆ φ, J φ) - ⨅ φ, J φ) / ((⨆ φ, J φ) + ⨅ φ, J φ)
    (∀ φ : ℝ, J φ = I₁ + I₂ + 2 * (exp (-(↑φ * I)) * Γ).re ∧
      J φ = I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * ‖γ‖ * Real.cos (φ - arg γ)) ∧
    (‖γ‖ ≤ 1 ∧ (‖γ‖ = 1 ↔ ∃ c : ℂ, E₂ =ᵐ[P] fun ω => c * E₁ ω) ∧
      (γ = 0 ↔ Γ = 0) ∧ (γ = 0 → ∀ φ : ℝ, J φ = I₁ + I₂) ∧
      (Γ - m₁ * (starRingEnd ℂ) m₂ = 0 → (γ = 0 ↔ m₁ = 0 ∨ m₂ = 0))) ∧
    (IsGreatest (Set.range J) (I₁ + I₂ + 2 * Real.sqrt (I₁ * I₂) * ‖γ‖) ∧
      IsLeast (Set.range J) (I₁ + I₂ - 2 * Real.sqrt (I₁ * I₂) * ‖γ‖) ∧
      V = 2 * Real.sqrt (I₁ * I₂) * ‖γ‖ / (I₁ + I₂)) ∧
    (V ≤ ‖γ‖ ∧ (V = ‖γ‖ ↔ I₁ = I₂ ∨ γ = 0) ∧ V ≤ 2 * Real.sqrt (I₂ / I₁) / (1 + I₂ / I₁) ∧
      (‖γ‖ = 1 → V = 2 * Real.sqrt (I₂ / I₁) / (1 + I₂ / I₁)) ∧
      (‖γ‖ = 1 → I₁ ≠ I₂ → V < 1))

end WantedExt.Physics
