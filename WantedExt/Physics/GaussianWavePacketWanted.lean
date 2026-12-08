/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.Fourier.HeisenbergUncertainty

/-! # Minimum uncertainty and free spreading of a Gaussian packet -/

open MeasureTheory
open scoped SchwartzMap

namespace WantedExt.Physics

/-- The Gaussian wave packet with position width `σ`, center `x0`, mean momentum `p0`
and reduced Planck constant `ℏ`:
`ψ₀(x) = (2πσ²)^(-1/4) exp(-(x - x0)²/(4σ²) + i p0 x/ℏ)`. -/
public noncomputable def gaussianPacket (σ x0 p0 ℏ : ℝ) (x : ℝ) : ℂ :=
  (((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(((x - x0) ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ) +
      Complex.I * (p0 : ℂ) * (x : ℂ) / (ℏ : ℂ))

/-- Position mean `⟨x⟩ = ∫ x |ψ|²`, for a unit vector `ψ`. -/
public noncomputable def positionMean (ψ : ℝ → ℂ) : ℝ :=
  ∫ x, x * ‖ψ x‖ ^ 2

/-- Position spread `Δx = (⟨x²⟩ - ⟨x⟩²)^(1/2)`, for a unit vector `ψ`. -/
public noncomputable def positionSpread (ψ : ℝ → ℂ) : ℝ :=
  Real.sqrt ((∫ x, x ^ 2 * ‖ψ x‖ ^ 2) - (positionMean ψ) ^ 2)

/-- Momentum mean `⟨p⟩ = ∫ conj(ψ) (-iℏψ')`, for a unit vector `ψ`. -/
public noncomputable def momentumMean (ψ : ℝ → ℂ) (ℏ : ℝ) : ℂ :=
  ∫ x, star (ψ x) * (-Complex.I * (ℏ : ℂ) * deriv ψ x)

/-- Momentum second moment `⟨p²⟩ = ∫ conj(ψ) (-ℏ²ψ'')`, for a unit vector `ψ`. -/
public noncomputable def momentumSecond (ψ : ℝ → ℂ) (ℏ : ℝ) : ℂ :=
  ∫ x, star (ψ x) * (-(ℏ : ℂ) ^ 2 * deriv (deriv ψ) x)

/-- Momentum spread `Δp = (⟨p²⟩ - ⟨p⟩²)^(1/2)`, via the real part, for a unit vector `ψ`. -/
public noncomputable def momentumSpread (ψ : ℝ → ℂ) (ℏ : ℝ) : ℝ :=
  Real.sqrt ((momentumSecond ψ ℏ - (momentumMean ψ ℏ) ^ 2).re)

/-- Angular-wavenumber Fourier transform `f̂(k) = (2π)^(-1/2) ∫ f(x) e^(-ikx) dx`
of a Schwartz function. -/
public noncomputable def fourierK (f : 𝓢(ℝ, ℂ)) (k : ℝ) : ℂ :=
  (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
    ∫ x, (f x) * Complex.exp (Complex.I * (((-k * x : ℝ)) : ℂ))

/-- Free-particle width `σ_t = √(σ² + (ℏt/(2mσ))²)` at time `t`. -/
public noncomputable def widthAt (σ ℏ m t : ℝ) : ℝ :=
  Real.sqrt (σ ^ 2 + (ℏ * t / (2 * m * σ)) ^ 2)

/-- A Gaussian packet saturates the Kennard bound, the Gaussians are the only
equality cases of the centered position-momentum inequality, and under free
motion the position spread grows while the momentum spread stays fixed.

Let `ℏ, m, σ > 0` and `x0, p0 ∈ ℝ`, with `ψ₀` the Gaussian packet above.
(1) `‖ψ₀‖ = 1`, `⟨x⟩ = x0`, `Δx = σ`, `⟨p⟩ = p0`, `Δp = ℏ/(2σ)`, so
`Δx Δp = ℏ/2`. (2) For a Schwartz function `f` with mean position `μ`,
equality `(∫|f|²)² = 4 ∫(x-μ)²|f|² ∫|f'|²` in the centered Heisenberg
inequality holds iff `f = 0` or `f(x) = C e^(-a(x-μ)²)` for some
`C ∈ ℂ ∖ {0}` and `a > 0`. (3) For the free evolution `ψ(t)` defined by
`ψ̂(t)(k) = e^(-iℏk²t/(2m)) ψ̂₀(k)`, also
`𝓕ψ(t)(ξ) = e^(-2π²iℏξ²t/m) 𝓕ψ₀(ξ)` with `k = 2πξ`, solving
`iℏ ∂_t ψ = -(ℏ²/2m) ∂_x²ψ` and staying normalized: the position density
is Gaussian of width `σ_t` about `x0 + p0 t/m`, the wavenumber and
momentum densities are independent of `t`, and
`Δx(t) Δp = (ℏ/2)√(1 + (ℏt/(2mσ²))²)`, equal to `ℏ/2` only at `t = 0`.

Expectations are `⟨F⟩ = ∫ conj(ψ) (Fψ)` on the Schwartz common domain of
the position operator `(Qψ)(x) = xψ(x)`, the momentum operator
`P = -iℏ d/dx`, and their squares, which need not be bounded on `L²`.

Sources: K. K. Likharev, Essential Graduate Physics: Quantum Mechanics,
§2.2, Free particle: Wave packets; Wikipedia, Uncertainty principle
(Kennard proof) and Wave packet (Gaussian packets); W. Heisenberg,
Zeitschrift für Physik 43 (1927), doi:10.1007/BF01397280, and
E. H. Kennard, Zeitschrift für Physik 44 (1927), doi:10.1007/BF01391200,
cited for attribution. The equality characterization is a proposed
specialization of the Cauchy–Schwarz equality case, unverified against the
original texts. -/
public theorem_wanted gaussian_wave_packet {ℏ m σ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hσ : 0 < σ) (x0 p0 : ℝ) :
    (eLpNorm (gaussianPacket σ x0 p0 ℏ) 2 volume = 1 ∧
      positionMean (gaussianPacket σ x0 p0 ℏ) = x0 ∧
      positionSpread (gaussianPacket σ x0 p0 ℏ) = σ ∧
      momentumMean (gaussianPacket σ x0 p0 ℏ) ℏ = (p0 : ℂ) ∧
      momentumSpread (gaussianPacket σ x0 p0 ℏ) ℏ = ℏ / (2 * σ) ∧
      positionSpread (gaussianPacket σ x0 p0 ℏ) *
        momentumSpread (gaussianPacket σ x0 p0 ℏ) ℏ = ℏ / 2) ∧
    (∀ f : 𝓢(ℝ, ℂ),
      let μ := (∫ y, y * ‖f y‖ ^ 2) / (∫ z, ‖f z‖ ^ 2)
      (((∫ x, ‖f x‖ ^ 2) ^ 2 =
        4 * (∫ x, (x - μ) ^ 2 * ‖f x‖ ^ 2) * (∫ x, ‖deriv f x‖ ^ 2)) ↔
        (f = 0 ∨
          ∃ C : ℂ, ∃ a : ℝ, C ≠ 0 ∧ 0 < a ∧
            ∀ x, f x = C * Complex.exp ((-a * (x - μ) ^ 2 : ℝ) : ℂ)))) ∧
    ∀ ψ : ℝ → 𝓢(ℝ, ℂ),
      (∀ x, (ψ 0) x = gaussianPacket σ x0 p0 ℏ x) →
      (∀ t k, fourierK (ψ t) k =
        Complex.exp (Complex.I * (((-ℏ * k ^ 2 * t / (2 * m) : ℝ)) : ℂ)) *
          fourierK (ψ 0) k) →
      ((∀ t ξ, FourierTransform.fourier (ψ t) ξ =
        Complex.exp (Complex.I *
          (((-2 * Real.pi ^ 2 * ℏ * ξ ^ 2 * t / m : ℝ)) : ℂ)) *
          FourierTransform.fourier (ψ 0) ξ) ∧
        (∀ t x, Complex.I * (ℏ : ℂ) * deriv (fun s : ℝ => (ψ s) x) t =
          -(((ℏ ^ 2 / (2 * m) : ℝ)) : ℂ) *
            deriv (deriv (fun y : ℝ => (ψ t) y)) x) ∧
        (∀ t, eLpNorm ⇑(ψ t) 2 volume = 1) ∧
        (∀ t, (widthAt σ ℏ m t) ^ 2 = σ ^ 2 + (ℏ * t / (2 * m * σ)) ^ 2) ∧
        (∀ t x, ‖(ψ t) x‖ ^ 2 =
          1 / (Real.sqrt (2 * Real.pi) * widthAt σ ℏ m t) *
            Real.exp (-(x - x0 - p0 * t / m) ^ 2 / (2 * (widthAt σ ℏ m t) ^ 2))) ∧
        (∀ t k, ‖fourierK (ψ t) k‖ ^ 2 = ‖fourierK (ψ 0) k‖ ^ 2) ∧
        (∀ t p, ‖fourierK (ψ t) (p / ℏ)‖ ^ 2 / ℏ =
          ‖fourierK (ψ 0) (p / ℏ)‖ ^ 2 / ℏ) ∧
        (∀ t, positionMean ⇑(ψ t) = x0 + p0 * t / m) ∧
        (∀ t, positionSpread ⇑(ψ t) = widthAt σ ℏ m t) ∧
        (∀ t, momentumSpread ⇑(ψ t) ℏ = ℏ / (2 * σ)) ∧
        (∀ t, positionSpread ⇑(ψ t) * momentumSpread ⇑(ψ t) ℏ =
          ℏ / 2 * Real.sqrt (1 + (ℏ * t / (2 * m * σ ^ 2)) ^ 2)) ∧
        ∀ t, (positionSpread ⇑(ψ t) * momentumSpread ⇑(ψ t) ℏ = ℏ / 2 ↔ t = 0))

end WantedExt.Physics
