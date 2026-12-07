/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions

/-! # Fraunhofer diffraction by two finite-width slits -/

open Filter MeasureTheory
open scoped Topology

namespace WantedExt.Physics

/-- In the scalar Fraunhofer model, two slits of width `a > 0`, centred at `±d/2` with
`d ≥ a`, are illuminated uniformly, coherently and normally at wavelength `λ > 0`.
The aperture integral has amplitude `2a sinc(β) cos(δ/2)`, with
`β = π a sin θ / λ` and `δ = 2π d sin θ / λ`. Its normalised squared norm is the
single-slit envelope times the two-source fringe factor, including at the origin.

The conclusions record the zeros, fringe orders and their intensities, accessible and missing
orders, and the finite central-lobe order count. Angular extrema are stated on
`(-π/2, π/2)`: grazing incidence is excluded because `cos θ = 0` there. At every noncentral
fringe maximum inside the central envelope lobe, the envelope derivative is nonzero and points
toward the centre; a larger local maximum exists in the inward half of that fringe. Outside
the central lobe, a coincident envelope critical point is also a critical point of the intensity.

For a screen at distance `L > 0`, `sin(arctan(y/L)) / (y/L) → 1` as `y → 0`, and the
paraxial fringe orders have spacing `λ L / d`. This limit specifies the small-angle substitution;
the spacing equality concerns the substituted model. No numerical tolerance is assigned to the
source's qualitative small-angle or far-field estimates.

The aperture model neglects polarisation, edge fields and the obliquity factor. Its physical
use requires the Fraunhofer regime `L ≫ (d+a)^2/λ`; neglecting edge fields is appropriate for
`a ≫ λ`, and omitting obliquity is appropriate at small angles. These are modelling limitations,
not a deduction from Maxwell's equations. Finite incoherent sources or limited temporal coherence
can reduce contrast; the integral here assumes ideal coherence.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
New Millennium Edition (Basic Books, 2010), Vol. I, §§30-1, 30-6 and 29-5,
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_29.html; T. Young, *Experiments and calculations
relative to physical optics*, Philosophical Transactions 94 (1804), 1–16,
doi:10.1098/rstl.1804.0001. -/
public theorem_wanted twoSlit_fraunhofer_pattern {lam a d : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hd : a ≤ d) :
    let k := PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber lam
    let apertures : Set ℝ :=
      Set.Icc (-d / 2 - a / 2) (-d / 2 + a / 2) ∪
        Set.Icc (d / 2 - a / 2) (d / 2 + a / 2)
    let A : ℝ → ℂ := fun θ =>
      ∫ y in apertures, Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))
    let β : ℝ → ℝ := fun θ => Real.pi * a * Real.sin θ / lam
    let δ : ℝ → ℝ := fun θ => 2 * Real.pi * d * Real.sin θ / lam
    let E : ℝ → ℝ := fun θ => Real.sinc (β θ) ^ 2
    let G : ℝ → ℝ := fun θ => Real.cos (δ θ / 2) ^ 2
    let F : ℝ → ℝ := fun θ => ‖A θ‖ ^ 2 / (2 * a) ^ 2
    let angles := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
    let interior := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let centralOrders : Set ℤ := {m | ∃ θ ∈ angles,
      d * Real.sin θ = (m : ℝ) * lam ∧ |a * Real.sin θ| < lam}
    (∀ θ : ℝ, IntegrableOn
      (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ)))
      apertures) ∧
    (∀ θ : ℝ, A θ = ((2 * a * Real.sinc (β θ) * Real.cos (δ θ / 2) : ℝ) : ℂ)) ∧
    (∀ θ : ℝ, F θ = E θ * G θ) ∧
    F 0 = 1 ∧
    (∀ θ : ℝ, 0 ≤ F θ ∧ F θ ≤ F 0) ∧
    (∀ θ : ℝ, F θ = 0 ↔
      (∃ n : ℤ, n ≠ 0 ∧ a * Real.sin θ = (n : ℝ) * lam) ∨
      (∃ m : ℤ, d * Real.sin θ = ((m : ℝ) + 1 / 2) * lam)) ∧
    (∀ θ : ℝ, G θ = 1 ↔ ∃ m : ℤ, d * Real.sin θ = (m : ℝ) * lam) ∧
    (∀ (θ : ℝ) (m : ℤ), d * Real.sin θ = (m : ℝ) * lam →
      F θ = Real.sinc (Real.pi * (m : ℝ) * a / d) ^ 2) ∧
    (∀ m : ℤ, (∃ θ ∈ angles, d * Real.sin θ = (m : ℝ) * lam) ↔
      |(m : ℝ)| * lam ≤ d) ∧
    (∀ (θ : ℝ) (m : ℤ), m ≠ 0 → d * Real.sin θ = (m : ℝ) * lam →
      (F θ = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ (m : ℝ) * a / d = (n : ℝ))) ∧
    (∀ m : ℤ, m ∈ centralOrders ↔ |(m : ℝ)| < d / a ∧ |(m : ℝ)| * lam ≤ d) ∧
    centralOrders.Finite ∧
    (lam ≤ a →
      (∀ m : ℤ, |(m : ℝ)| < d / a → |(m : ℝ)| * lam ≤ d) ∧
      (centralOrders.ncard : ℤ) = 2 * ⌈d / a⌉ - 1) ∧
    IsLocalMax F 0 ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      |a * Real.sin θ| < lam → (IsLocalMax F θ ↔ m = 0)) ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → m ≠ 0 →
      d * Real.sin θ = (m : ℝ) * lam → |a * Real.sin θ| < lam →
      deriv F θ = deriv E θ ∧ θ * deriv E θ < 0 ∧
      ∃ φ ∈ interior, θ * φ > 0 ∧ |φ| < |θ| ∧
        |Real.sin φ - Real.sin θ| < lam / (2 * d) ∧
        IsLocalMax F φ ∧ F θ < F φ) ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      lam ≤ |a * Real.sin θ| → deriv E θ = 0 → deriv F θ = 0) ∧
    ∀ L : ℝ, 0 < L →
      Tendsto (fun y : ℝ => Real.sin (Real.arctan (y / L)) / (y / L))
        (𝓝[≠] 0) (𝓝 1) ∧
      (∀ m : ℤ,
        d * (((m : ℝ) * lam * L / d) / L) = (m : ℝ) * lam ∧
        ((m + 1 : ℤ) : ℝ) * lam * L / d - (m : ℝ) * lam * L / d = lam * L / d) ∧
      (∀ y : ℝ, Real.cos (Real.pi * d * (y / L) / lam) ^ 2 = 1 ↔
        ∃ m : ℤ, y = (m : ℝ) * lam * L / d)

end WantedExt.Physics
