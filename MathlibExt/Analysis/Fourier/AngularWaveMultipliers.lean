/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The angular formulas and Euclidean domain are adapted from openai/math at
revision 3344da59991ed94f9ba711217b29c1d760badfa6:

* `lean/OAI/Analysis/Fourier/LocalSmoothing/Definitions.lean`, lines 21–53
* `lean/OAI/Analysis/Fourier/Wave/Basic.lean`, lines 8–11

Authors: OpenAI (project attribution in `lean/formalization.yaml`).
License: Apache-2.0. Neither source file nor its license names a copyright holder.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Angular-frequency wave multipliers

Mathlib's Fourier kernels use cyclic frequency. Evaluating the transforms at the
argument divided by `2π` removes `2π` from each phase. For the inverse, the
change from cyclic frequency `η` to angular frequency `ξ = 2π η` also gives
`dη = (2π)⁻ⁿ dξ`, accounting for the inverse prefactor.

All formulas use the Bochner integral convention: a nonintegrable integrand
has integral zero. No inversion theorem for arbitrary functions is asserted.
A frequency-localized half-wave with cutoff `φ` at scale `h` uses
`multiplier (fun ξ ↦ halfWaveSymbol t ξ * φ (h • ξ)) f`.

## References

* OpenAI, [*Local smoothing for the Euclidean wave equation*][local-smoothing],
  introduction and §1.3, for `U(t) = exp(-it|D|)`, the observation interval `[1, 2]`,
  the Bessel operator `J = (1 - Δ)^(1/2)`, and the angular Fourier convention.

[local-smoothing]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

noncomputable section

namespace AngularFourier

variable {n : ℕ}

/-- The angular forward transform at `ξ` integrates `exp (-i x ⋅ ξ) * f x` over `x`,
with no prefactor. The Bochner integral is zero when its integrand is not integrable. -/
def fourier (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕 f ((2 * Real.pi)⁻¹ • ξ)

/-- The angular inverse transform at `x` is `(2π)⁻ⁿ` times the integral of
`exp (i x ⋅ ξ) * g ξ` over `ξ`.
The Bochner integral is zero when the integrand is not integrable. -/
def fourierInv (g : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi) ^ n)⁻¹ • 𝓕⁻ g ((2 * Real.pi)⁻¹ • x)

private theorem scaled_inner (x y : EuclideanSpace ℝ (Fin n)) :
    (2 * Real.pi) * ⟪x, (2 * Real.pi)⁻¹ • y⟫ = ⟪x, y⟫ := by
  have h : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The angular forward transform is the Bochner integral with phase `exp (-i x ⋅ ξ)`.
The integral is zero if its integrand is not integrable. -/
theorem fourier_eq_integral (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    fourier f ξ = ∫ x, Complex.exp (↑(-⟪x, ξ⟫) * Complex.I) * f x := by
  rw [fourier, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [neg_mul, scaled_inner, smul_eq_mul]

/-- The angular inverse is `(2π)⁻ⁿ` times the Bochner integral with phase `exp (i x ⋅ ξ)`.
The integral is zero if its integrand is not integrable. -/
theorem fourierInv_eq_integral (g : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    fourierInv g x =
      ((2 * Real.pi) ^ n)⁻¹ • (∫ ξ, Complex.exp (↑⟪x, ξ⟫ * Complex.I) * g ξ) := by
  rw [fourierInv, Real.fourierInv_eq']
  refine congrArg (fun z : ℂ ↦ ((2 * Real.pi) ^ n)⁻¹ • z) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [scaled_inner, smul_eq_mul, real_inner_comm ξ x]

/-- Invert the weighted angular spectrum `ξ ↦ m ξ * fourier f ξ` using `fourierInv`.
The Fourier integrals use the Bochner convention; in particular, the result is zero everywhere
if the weighted spectrum is not integrable. -/
def multiplier (m f : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fourierInv (fun ξ ↦ m ξ * fourier f ξ)

/-- The angular-frequency symbol `exp (-i t |ξ|)` for the half-wave. -/
def halfWaveSymbol (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-(↑(t * ‖ξ‖) * Complex.I))

/-- The real Bessel symbol `(1 + |ξ|²)^(s/2)`. -/
def besselSymbol (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

/-- The Bessel symbol with the additional real power of `log (2 + √(1 + |ξ|²))`. -/
def logBesselSymbol (s B : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  besselSymbol s ξ * Real.log (2 + Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ B

/-- The angular half-wave `U(t)`, the inverse transform of
`ξ ↦ exp (-i t |ξ|) * fourier f ξ`. The integrals are Bochner integrals, so the
result is zero everywhere if this weighted spectrum is not integrable. -/
def halfWave (t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  multiplier (halfWaveSymbol t) f

/-- The angular Bessel operator `J^s`, the inverse transform of
`ξ ↦ (1 + |ξ|²)^(s/2) * fourier f ξ`. The integrals are Bochner integrals, so the
result is zero everywhere if this weighted spectrum is not integrable. -/
def besselPotential (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  multiplier (fun ξ ↦ ↑(besselSymbol s ξ)) f

/-- The angular operator `J^s [log (2 + J)]^B`, the inverse transform of
`ξ ↦ logBesselSymbol s B ξ * fourier f ξ`. The integrals are Bochner integrals, so the
result is zero everywhere if this weighted spectrum is not integrable. -/
def logBesselPotential (s B : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  multiplier (fun ξ ↦ ↑(logBesselSymbol s B ξ)) f

/-- Product Lebesgue measure, with the time factor restricted to the closed interval `[1, 2]`. -/
def observationMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n) × ℝ) :=
  volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))

end AngularFourier
