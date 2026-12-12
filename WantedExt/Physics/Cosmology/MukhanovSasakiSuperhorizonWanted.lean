/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Mukhanov–Sasaki equation and superhorizon conservation of `𝓡` -/

open Set
open scoped ContDiff

namespace WantedExt.Physics.Cosmology

/-- **Mukhanov–Sasaki equation and conservation of the comoving curvature perturbation.** Units
`c = ħ = 8πG = 1`. A scalar field `φ` with potential `V` drives a spatially flat FLRW background
`a(η)²(-dη² + |dx|²)` in conformal time on an open interval `I`: `𝓗 = a'/a > 0`, `φ̄' ≠ 0`,
Friedmann `𝓗² = (φ̄'²/2 + a²V(φ̄))/3` and Klein–Gordon `φ̄'' + 2𝓗φ̄' + a²V'(φ̄) = 0`. A Fourier
mode of wavenumber `k ≥ 0` of the scalar perturbations in longitudinal gauge with no anisotropic
stress (`Φ = Ψ`, Bardeen potential `Ψ`, field perturbation `δφ`) satisfies the linearized
`00` and `0i` Einstein equations and the perturbed Klein–Gordon equation
`-k²Ψ - 3𝓗(Ψ' + 𝓗Ψ) = ½(φ̄'δφ' - φ̄'²Ψ + a²V'(φ̄)δφ)`, `Ψ' + 𝓗Ψ = ½ φ̄'δφ`,
`δφ'' + 2𝓗δφ' + k²δφ + a²V''(φ̄)δφ - 4φ̄'Ψ' + 2a²V'(φ̄)Ψ = 0`.
Let `𝓡 = Ψ + 𝓗δφ/φ̄'` (gauge invariant), `z = aφ̄'/𝓗`, `v = z𝓡`. Then

(i) `(z²𝓡')' + k²z²𝓡 = 0` and `v'' + (k² - z''/z)v = 0` (the mode equations of the second-order
action `½∫(v'² - |∇v|² + (z''/z)v²)`); (ii) `𝓡' = -(2𝓗/φ̄'²) k² Ψ`; (iii) for `η₁ ≤ η₂` in `I`,
`|𝓡(η₂) - 𝓡(η₁)| ≤ 2k² ∫_{η₁}^{η₂} (𝓗/φ̄'²)|Ψ| dη`, so `𝓡` is constant up to `O(k²)` outside the
Hubble radius; and at `k = 0` every solution of `(z²𝓡')' = 0` is `C₁ + C₂ ∫^η dη̃/z²`.

Sources: V. F. Mukhanov, "Gravitational instability of the universe filled with a scalar
field", JETP Lett. 41 (1985), 493; M. Sasaki, "Large scale quantum fluctuations in the
inflationary universe", Prog. Theor. Phys. 76 (1986), 1036; V. F. Mukhanov, H. A. Feldman and
R. H. Brandenberger, "Theory of cosmological perturbations", Phys. Rep. 215 (1992), 203–333,
https://doi.org/10.1016/0370-1573(92)90044-Z; V. Mukhanov, *Physical Foundations of
Cosmology*, Cambridge University Press, 2005, ISBN 978-0-521-56398-7, Chapter 8. -/
public theorem_wanted mukhanov_sasaki_superhorizon (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V)
    (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) (a φb : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a I) (hφb : ContDiffOn ℝ ∞ φb I) (hapos : ∀ η ∈ I, 0 < a η)
    (h𝓗 : ∀ η ∈ I, 0 < deriv a η / a η) (hφb' : ∀ η ∈ I, deriv φb η ≠ 0)
    (hFried : ∀ η ∈ I, (deriv a η / a η) ^ 2 = (deriv φb η ^ 2 / 2 + a η ^ 2 * V (φb η)) / 3)
    (hKG : ∀ η ∈ I, deriv (deriv φb) η + 2 * (deriv a η / a η) * deriv φb η +
      a η ^ 2 * deriv V (φb η) = 0)
    (k : ℝ) (hk : 0 ≤ k) (Ψ δφ : ℝ → ℝ) (hΨ : ContDiffOn ℝ ∞ Ψ I) (hδφ : ContDiffOn ℝ ∞ δφ I)
    (h00 : ∀ η ∈ I, -k ^ 2 * Ψ η - 3 * (deriv a η / a η) * (deriv Ψ η + deriv a η / a η * Ψ η) =
      (deriv φb η * deriv δφ η - deriv φb η ^ 2 * Ψ η + a η ^ 2 * deriv V (φb η) * δφ η) / 2)
    (h0i : ∀ η ∈ I, deriv Ψ η + deriv a η / a η * Ψ η = deriv φb η * δφ η / 2)
    (hδKG : ∀ η ∈ I, deriv (deriv δφ) η + 2 * (deriv a η / a η) * deriv δφ η + k ^ 2 * δφ η +
      a η ^ 2 * deriv (deriv V) (φb η) * δφ η - 4 * deriv φb η * deriv Ψ η +
      2 * a η ^ 2 * deriv V (φb η) * Ψ η = 0) :
    let 𝓗 := fun η => deriv a η / a η
    let z := fun η => a η * deriv φb η / 𝓗 η
    let R := fun η => Ψ η + 𝓗 η * δφ η / deriv φb η
    let v := fun η => z η * R η
    (∀ η ∈ I, deriv (fun s => z s ^ 2 * deriv R s) η + k ^ 2 * z η ^ 2 * R η = 0) ∧
    (∀ η ∈ I, deriv (deriv v) η + (k ^ 2 - deriv (deriv z) η / z η) * v η = 0) ∧
    (∀ η ∈ I, deriv R η = -(2 * 𝓗 η / deriv φb η ^ 2) * k ^ 2 * Ψ η) ∧
    (∀ η₁ ∈ I, ∀ η₂ ∈ I, η₁ ≤ η₂ →
      |R η₂ - R η₁| ≤ 2 * k ^ 2 * ∫ η in η₁..η₂, 𝓗 η / deriv φb η ^ 2 * |Ψ η|) ∧
    ∀ Rf : ℝ → ℝ, ContDiffOn ℝ 2 Rf I →
      (∀ η ∈ I, deriv (fun s => z s ^ 2 * deriv Rf s) η = 0) →
      ∀ η₁ ∈ I, ∃ C₁ C₂ : ℝ, ∀ η ∈ I, Rf η = C₁ + C₂ * ∫ s in η₁..η, 1 / z s ^ 2

end WantedExt.Physics.Cosmology
