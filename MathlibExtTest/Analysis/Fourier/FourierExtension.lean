/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FourierExtension

/-!
# Tests for the Fourier extension operator

For any compact smoothly embedded hypersurface `S` of `ℝ^d` and any finite smooth surface
measure `σ` on it, as in the hypotheses of `fourierExtension`:

* the operator's value at `x` is its defining integral;
* at the origin it is the integral of `g` against `σ`;
* its norm is at most the integral of `‖g‖` against `σ`, since the exponential factor has
  modulus `1`;
* it sends the zero function to zero;
* it is the Fourier extension of `g` against `σ`.

For the Fourier extension against an arbitrary measure on `ℝ^d`:

* against the Dirac measure at `ξ₀` it is `g(ξ₀) e^{2πi⟪x, ξ₀⟫}`;
* against Lebesgue measure it is Mathlib's inverse Fourier transform `𝓕⁻`.
-/

open MeasureTheory
open scoped ENNReal ContDiff Manifold FourierTransform
open MathlibExt.Analysis.FourierExtensionWanted MathlibExt.Analysis.Fourier

namespace MathlibExtTest.Analysis.Fourier.FourierExtension

variable {d : ℕ} (hd : 2 ≤ d) {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d - 1))) H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (ι : M → EuclideanSpace ℝ (Fin d))
  (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ ι)
  (hS : IsCompact (Set.range ι)) (β : EuclideanSpace ℝ (Fin d) → ℝ)
  (hβ0 : ∀ ξ ∈ Set.range ι, 0 ≤ β ξ) (hβs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (β ∘ ι))
  (hβc : HasCompactSupport (β ∘ ι))
  (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
  (hσ : σ = ((Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict (Set.range ι)).withDensity
    (fun ξ ↦ ENNReal.ofReal (β ξ)))

-- The value of the operator at `x` is its defining integral.
example (g : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ })
    (x : EuclideanSpace ℝ (Fin d)) :
    (fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).1 g x =
      ∫ ξ, g.1 ξ * Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) ∂σ :=
  (fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).2 g x

-- At the origin the operator gives the integral of `g`.
example (g : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ }) :
    (fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).1 g 0 = ∫ ξ, g.1 ξ ∂σ := by
  rw [(fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).2]
  simp

-- The norm of the operator's value is at most the integral of `‖g‖`.
example (g : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ })
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).1 g x‖ ≤ ∫ ξ, ‖g.1 ξ‖ ∂σ := by
  rw [(fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).2]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards with ξ
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

-- The operator sends the zero function to zero.
example (x : EuclideanSpace ℝ (Fin d)) :
    (fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).1 ⟨0, integrable_zero _ _ _⟩ x = 0 := by
  rw [(fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).2]
  simp

-- The operator is the Fourier extension of `g` against `σ`.
example (g : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ })
    (x : EuclideanSpace ℝ (Fin d)) :
    (fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).1 g x =
      fourierExtensionOfMeasure σ g.1 x := by
  rw [(fourierExtension hd I ι hι hS β hβ0 hβs hβc σ hσ).2, fourierExtensionOfMeasure_apply]

-- Against the Dirac measure at `ξ₀`, the Fourier extension is `g(ξ₀) e^{2πi⟪x, ξ₀⟫}`.
example (g : EuclideanSpace ℝ (Fin d) → ℂ) (ξ₀ x : EuclideanSpace ℝ (Fin d)) :
    fourierExtensionOfMeasure (Measure.dirac ξ₀) g x =
      g ξ₀ * Complex.exp (↑(2 * Real.pi * inner ℝ x ξ₀) * Complex.I) := by
  rw [fourierExtensionOfMeasure_apply, integral_dirac]

-- Against Lebesgue measure, the Fourier extension is Mathlib's inverse Fourier transform.
example (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExtensionOfMeasure volume g x = 𝓕⁻ g x :=
  fourierExtensionOfMeasure_eq_fourierIntegral volume g x

end MathlibExtTest.Analysis.Fourier.FourierExtension
