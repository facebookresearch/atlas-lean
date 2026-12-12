/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistribution
public import MathlibExt.Analysis.Distribution.SokhotskiPlemeljBoundaryValues

/-! # Feynman's positive-frequency delta function on the real line -/

open Filter MeasureTheory Set

namespace WantedExt.Physics

open MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistributionWanted
open MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

/-- Feynman's `δ₊`, the boundary distribution `uMinus = (x - i0)⁻¹` scaled by `1 / (π i)`: on
every complex-valued Schwartz function `φ` on `ℝ`,
`δ₊(φ) = lim_{ε → 0⁺} (π i)⁻¹ ∫ φ(x) / (x - i ε) dx`. It is a tempered distribution, so it is
continuous and complex-linear in `φ`. -/
@[expose] public noncomputable def feynmanDeltaPlus : TemperedDistribution ℝ ℂ :=
  ((Real.pi : ℂ) * Complex.I)⁻¹ • uMinus

/-- **Principal-value and positive-frequency forms of Feynman's δ₊.** On every complex-valued
Schwartz function `φ` on `ℝ`, `feynmanDeltaPlus φ` is the boundary value
`lim_{ε → 0⁺} (π i)⁻¹ ∫ (x - i ε)⁻¹ φ(x) dx`. The complex principal value
`principalValuePairing φ` is the limit of the symmetric truncations of `φ(x) / x`, and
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
      (nhdsWithin 0 (Ioi 0)) (nhds (principalValuePairing φ)) ∧
    feynmanDeltaPlus φ = TemperedDistribution.delta (0 : ℝ) φ +
      ((Real.pi : ℂ) * Complex.I)⁻¹ * principalValuePairing φ ∧
    feynmanDeltaPlus φ = (Real.pi : ℂ)⁻¹ *
      ∫ ω : ℝ in Ioi 0,
        (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * φ x ∂volume) ∂volume

end WantedExt.Physics
