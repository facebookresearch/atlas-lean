/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Distribution.CauchyPrincipalValue
public import MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistribution

/-! # Feynman's positive-frequency delta function on the real line -/

open Filter MeasureTheory Set

namespace WantedExt.Physics

open MathlibExt.Analysis.Distribution.CauchyPrincipalValueWanted
open MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistributionWanted

/-- Feynman's `δ₊`, obtained by scaling the limiting minus Plemelj distribution by `1 / (π i)`.
Its type includes continuity and complex linearity on complex-valued Schwartz functions. -/
public noncomputable def feynmanDeltaPlus : TemperedDistribution ℝ ℂ :=
  ((Real.pi : ℂ) * Complex.I)⁻¹ •
    exists_temperedDistribution_tendsto_inv_add_mul_I.2.choose_spec.choose

/-- The complex principal value of `φ(x) / x`, using the real principal-value theorem on the
real and imaginary parts of the Schwartz function separately. -/
public noncomputable def feynmanPrincipalValue (φ : SchwartzMap ℝ ℂ) : ℂ :=
  ((cauchyPrincipalValue_exists (SchwartzMap.postcompCLM Complex.reCLM φ)).choose : ℂ) +
    Complex.I *
      ((cauchyPrincipalValue_exists (SchwartzMap.postcompCLM Complex.imCLM φ)).choose : ℂ)

/-- Feynman's positive-frequency delta is the tempered distribution on `ℝ` given, on every
complex-valued Schwartz function `φ`, by the boundary value
`δ₊(φ) = lim_{ε → 0⁺} (π i)⁻¹ ∫ (x - i ε)⁻¹ φ(x) dx`.
The complex principal value is the limit of the symmetric truncations of `φ(x) / x`, and
`δ₊(φ) = φ(0) + (π i)⁻¹ p.v. ∫ φ(x) / x dx`.
With the angular-frequency convention `φ̂(ω) = ∫ exp(-i ω x) φ(x) dx`, one also has
`δ₊(φ) = π⁻¹ ∫₀^∞ φ̂(ω) dω`. All integrals use Lebesgue measure and both limits are
right-sided at zero. The positive-frequency integral uses the explicit angular kernel,
corresponding to Mathlib's Fourier transform at `ω / (2 * π)`.

Source: R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76
(1949), 769–789, §2, Eq. (3), p. 772. https://doi.org/10.1103/PhysRev.76.769 -/
public theorem_wanted feynman_positive_frequency_delta (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ((Real.pi : ℂ) * Complex.I)⁻¹ * uMinusEps ε φ)
      (nhdsWithin 0 (Ioi 0)) (nhds (feynmanDeltaPlus φ)) ∧
    Tendsto (fun ε : ℝ => ∫ x : ℝ in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ) ∂volume)
      (nhdsWithin 0 (Ioi 0)) (nhds (feynmanPrincipalValue φ)) ∧
    feynmanDeltaPlus φ = TemperedDistribution.delta (0 : ℝ) φ +
      ((Real.pi : ℂ) * Complex.I)⁻¹ * feynmanPrincipalValue φ ∧
    feynmanDeltaPlus φ = (Real.pi : ℂ)⁻¹ *
      ∫ ω : ℝ in Ioi 0,
        (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * φ x ∂volume) ∂volume

end WantedExt.Physics
