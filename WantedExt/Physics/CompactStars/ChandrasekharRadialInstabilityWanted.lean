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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Chandrasekhar's relativistic radial instability criterion -/

open Set Filter Topology

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- A static spherically symmetric perfect-fluid star of radius `R` in general relativity
(`G = c = 1`, metric `-e^{2Φ}dt² + e^{2Λ}dr² + r²dΩ²`): on `[0, R]` the density `ρ > 0`,
pressure `p`, mass `m`, `Φ` and `Λ` are continuous, `p > 0` on `[0, R)`, `p R = 0`, `m 0 = 0`,
`Λ 0 = 0`, `e^{-2Λ} = 1 - 2m/r` with `2m < r` on `(0, R]`, the exterior matching
`e^{2Φ(R)} = 1 - 2m(R)/R` holds, and on `(0, R)` `m' = 4πr²ρ`,
`Φ' = (m + 4πr³p)/(r(r - 2m))` and the TOV equation `p' = -(ρ + p)Φ'`. -/
def starTOVStar (R : ℝ) (ρ p m Φ Λ : ℝ → ℝ) : Prop :=
  0 < R ∧ (∀ r ∈ Icc 0 R, 0 < ρ r) ∧ (∀ r ∈ Ico 0 R, 0 < p r) ∧ p R = 0 ∧ m 0 = 0 ∧
  Λ 0 = 0 ∧ ContinuousOn ρ (Icc 0 R) ∧ ContinuousOn p (Icc 0 R) ∧
  ContinuousOn m (Icc 0 R) ∧ ContinuousOn Φ (Icc 0 R) ∧ ContinuousOn Λ (Icc 0 R) ∧
  (∀ r ∈ Ioc 0 R, 2 * m r < r ∧ Real.exp (-2 * Λ r) = 1 - 2 * m r / r) ∧
  Real.exp (2 * Φ R) = 1 - 2 * m R / R ∧
  ∀ r ∈ Ioo 0 R, HasDerivAt m (4 * Real.pi * r ^ 2 * ρ r) r ∧
    HasDerivAt Φ ((m r + 4 * Real.pi * r ^ 3 * p r) / (r * (r - 2 * m r))) r ∧
    HasDerivAt p (-(ρ r + p r) * ((m r + 4 * Real.pi * r ^ 3 * p r) / (r * (r - 2 * m r)))) r

/-- Kinetic weight `W = (ρ + p) e^{3Λ + Φ} / r²` of the radial pulsation equation. -/
noncomputable def starPulsW (ρ p Φ Λ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (ρ r + p r) * Real.exp (3 * Λ r + Φ r) / r ^ 2

/-- Stiffness `P = Γ₁ p e^{Λ + 3Φ} / r²` of the radial pulsation equation. -/
noncomputable def starPulsP (Γ₁ p Φ Λ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Γ₁ r * p r * Real.exp (Λ r + 3 * Φ r) / r ^ 2

/-- Potential term
`Q = e^{Λ + 3Φ}/r² · ((p')²/(ρ + p) - 4p'/r - 8π e^{2Λ} p (ρ + p))`. -/
noncomputable def starPulsQ (ρ p Φ Λ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (Λ r + 3 * Φ r) / r ^ 2 *
    (deriv p r ^ 2 / (ρ r + p r) - 4 * deriv p r / r -
      8 * Real.pi * Real.exp (2 * Λ r) * p r * (ρ r + p r))

/-- Rayleigh quotient `∫₀^R (P ζ'² - Q ζ²) dr / ∫₀^R W ζ² dr` in the renormalized displacement
`ζ = r² e^{-Φ} ξ`. -/
noncomputable def starPulsRayleigh (R : ℝ) (Γ₁ ρ p Φ Λ ζ : ℝ → ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..R, (starPulsP Γ₁ p Φ Λ r * deriv ζ r ^ 2 - starPulsQ ρ p Φ Λ r * ζ r ^ 2)) /
    ∫ r in (0 : ℝ)..R, starPulsW ρ p Φ Λ r * ζ r ^ 2

/-- Admissible displacements: `ζ = r³ η` with `η` of class `C¹` on `[0, R]` (regular at the
center) and `ζ` not identically zero on `(0, R)`. -/
def starPulsAdmissible (R : ℝ) (ζ : ℝ → ℝ) : Prop :=
  (∃ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Icc 0 R) ∧ ∀ r ∈ Icc 0 R, ζ r = r ^ 3 * η r) ∧
  ∃ r ∈ Ioo 0 R, ζ r ≠ 0

/-- Fundamental value `σ₀² = inf` of the Rayleigh quotient over admissible displacements. -/
noncomputable def starPulsFundamental (R : ℝ) (Γ₁ ρ p Φ Λ : ℝ → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ ζ : ℝ → ℝ, starPulsAdmissible R ζ ∧ s = starPulsRayleigh R Γ₁ ρ p Φ Λ ζ}

/-- `ζ` is a radial normal mode with eigenvalue `ω²`: admissible, `C²` on `(0, R)`, solving
`(P ζ')' + (Q + ω² W) ζ = 0`, with vanishing Lagrangian pressure perturbation
`Δp = -Γ₁ p e^{Φ} ζ' / r² → 0` at the surface. -/
def starPulsMode (R : ℝ) (Γ₁ ρ p Φ Λ : ℝ → ℝ) (ω2 : ℝ) (ζ : ℝ → ℝ) : Prop :=
  starPulsAdmissible R ζ ∧ ContDiffOn ℝ 2 ζ (Ioo 0 R) ∧
  (∀ r ∈ Ioo 0 R, deriv (fun s => starPulsP Γ₁ p Φ Λ s * deriv ζ s) r +
    (starPulsQ ρ p Φ Λ r + ω2 * starPulsW ρ p Φ Λ r) * ζ r = 0) ∧
  Tendsto (fun r => Γ₁ r * p r * Real.exp (Φ r) * deriv ζ r / r ^ 2) (𝓝[<] R) (𝓝 0)

end

/-- **Chandrasekhar's radial instability theorem.** For a static TOV star with `C¹` density `ρ`
and `C¹` positive adiabatic index `Γ₁`, the fundamental value `σ₀²` of the Rayleigh quotient is
the eigenvalue of a normal mode and lies below every eigenvalue, and the star has an exponentially
growing radial mode (`ω² < 0`) if and only if `σ₀² < 0`.

For homogeneous stars with constant `Γ₁ = Γ`, the homologous trial displacement `ξ = r e^{Φ}`
(`ζ = r³`) gives a critical index `Γ_c(y)` depending only on the compactness `y = 2M/R`, with
`Γ_c(y) = 4/3 + (19/42) y + o(y)` as `y → 0⁺`: the trial quotient is negative exactly when
`Γ < Γ_c(y)`, and then the star is dynamically unstable. The general-profile post-Newtonian
coefficient `K > 0` for non-uniform polytropes is not stated here.

Sources: S. Chandrasekhar, Phys. Rev. Lett. 12 (1964), 114, erratum 437,
<https://doi.org/10.1103/PhysRevLett.12.114>; S. Chandrasekhar, "The dynamical instability of
gaseous masses approaching the Schwarzschild limit in general relativity", Astrophys. J. 140
(1964), 417 (ADS 1964ApJ...140..417C). -/
public theorem_wanted chandrasekhar_radial_instability :
    (∀ (R : ℝ) (Γ₁ ρ p m Φ Λ : ℝ → ℝ), starTOVStar R ρ p m Φ Λ →
      ContDiffOn ℝ 1 Γ₁ (Icc 0 R) → ContDiffOn ℝ 1 ρ (Icc 0 R) → (∀ r ∈ Icc 0 R, 0 < Γ₁ r) →
      (∃ ζ : ℝ → ℝ, starPulsMode R Γ₁ ρ p Φ Λ (starPulsFundamental R Γ₁ ρ p Φ Λ) ζ) ∧
      (∀ (ω2 : ℝ) (ζ : ℝ → ℝ), starPulsMode R Γ₁ ρ p Φ Λ ω2 ζ →
        starPulsFundamental R Γ₁ ρ p Φ Λ ≤ ω2) ∧
      ((∃ ω2 : ℝ, ω2 < 0 ∧ ∃ ζ : ℝ → ℝ, starPulsMode R Γ₁ ρ p Φ Λ ω2 ζ) ↔
        starPulsFundamental R Γ₁ ρ p Φ Λ < 0)) ∧
    ∃ Γc : ℝ → ℝ, Tendsto (fun y => (Γc y - 4 / 3) / y) (𝓝[>] 0) (𝓝 (19 / 42)) ∧
      ∀ (R ρ₀ Γ : ℝ) (ρ p m Φ Λ : ℝ → ℝ), starTOVStar R ρ p m Φ Λ →
        (∀ r ∈ Icc 0 R, ρ r = ρ₀) → 0 < Γ →
        (starPulsRayleigh R (fun _ => Γ) ρ p Φ Λ (fun r => r ^ 3) < 0 ↔
          Γ < Γc (2 * m R / R)) ∧
        (Γ < Γc (2 * m R / R) → starPulsFundamental R (fun _ => Γ) ρ p Φ Λ < 0)

end WantedExt.Physics.CompactStars
