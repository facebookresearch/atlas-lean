/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The angular formulas and Euclidean domain are adapted from openai/math at
revision 3344da59991ed94f9ba711217b29c1d760badfa6:

* `lean/OAI/Analysis/Fourier/LocalSmoothing/Definitions.lean`
* `lean/OAI/Analysis/Fourier/Wave/Basic.lean`

Both files are licensed under Apache-2.0; the recorded file-history author
for both is Dan Roberts. Neither file has a separate copyright-holder notice.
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

The operators use the Bochner integral convention, without asserting inversion for
arbitrary functions. A frequency-localized half-wave with cutoff `φ` at scale `h`
uses `multiplier (fun ξ ↦ halfWaveSymbol t ξ * φ (h • ξ)) f`.
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

noncomputable section

namespace AngularFourier

/-- The Euclidean space of spatial or angular-frequency vectors in dimension `n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The forward transform in angular frequency, with negative phase and no prefactor. -/
def fourier (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  𝓕 f ((2 * Real.pi)⁻¹ • ξ)

/-- The inverse transform in angular frequency, with positive phase and prefactor `(2π)⁻ⁿ`. -/
def fourierInv (g : Space n → ℂ) (x : Space n) : ℂ :=
  ((2 * Real.pi) ^ n)⁻¹ • 𝓕⁻ g ((2 * Real.pi)⁻¹ • x)

private theorem scaled_inner (x y : Space n) :
    (2 * Real.pi) * ⟪x, (2 * Real.pi)⁻¹ • y⟫ = ⟪x, y⟫ := by
  have h : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The angular forward transform is the Lebesgue integral with kernel `exp (-i x ⋅ ξ)`. -/
theorem fourier_eq_integral (f : Space n → ℂ) (ξ : Space n) :
    fourier f ξ = ∫ x, Complex.exp (↑(-⟪x, ξ⟫) * Complex.I) * f x := by
  rw [fourier, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [neg_mul, scaled_inner, smul_eq_mul]

/-- The angular inverse is the Lebesgue integral with kernel `exp (i x ⋅ ξ)` times `(2π)⁻ⁿ`. -/
theorem fourierInv_eq_integral (g : Space n → ℂ) (x : Space n) :
    fourierInv g x =
      ((2 * Real.pi) ^ n)⁻¹ • (∫ ξ, Complex.exp (↑⟪x, ξ⟫ * Complex.I) * g ξ) := by
  rw [fourierInv, Real.fourierInv_eq']
  refine congrArg (fun z : ℂ ↦ ((2 * Real.pi) ^ n)⁻¹ • z) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [scaled_inner, smul_eq_mul, real_inner_comm ξ x]

/-- Apply a symbol by pointwise multiplication in angular frequency. -/
def multiplier (m : Space n → ℂ) (f : Space n → ℂ) : Space n → ℂ :=
  fourierInv (fun ξ ↦ m ξ * fourier f ξ)

/-- The angular-frequency symbol `exp (-i t |ξ|)` for the half-wave. -/
def halfWaveSymbol (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (-(↑(t * ‖ξ‖) * Complex.I))

/-- The real Bessel symbol `(1 + |ξ|²)^(s/2)`. -/
def besselSymbol (s : ℝ) (ξ : Space n) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

/-- The Bessel symbol with the additional real power of `log (2 + √(1 + |ξ|²))`. -/
def logBesselSymbol (s B : ℝ) (ξ : Space n) : ℝ :=
  besselSymbol s ξ * Real.log (2 + Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ B

/-- The angular half-wave `U(t)`. -/
def halfWave (t : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  multiplier (halfWaveSymbol t) f

/-- The Bessel operator `J^s` in the angular convention. -/
def besselPotential (s : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  multiplier (fun ξ ↦ ↑(besselSymbol s ξ)) f

/-- The logarithmically weighted Bessel operator `J^s [log (2 + J)]^B`. -/
def logBesselPotential (s B : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  multiplier (fun ξ ↦ ↑(logBesselSymbol s B ξ)) f

/-- Product Lebesgue measure, with the time factor restricted to the closed interval `[1, 2]`. -/
def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))

end AngularFourier
