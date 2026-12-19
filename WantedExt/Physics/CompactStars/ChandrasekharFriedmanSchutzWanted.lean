/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The Chandrasekhar–Friedman–Schutz criterion for rotating stars -/

open MeasureTheory

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Coriolis cross product `ẑ × ξ = (-ξ₂, ξ₁, 0)` of a complex displacement vector. -/
def starCFSZCross (ξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![-ξ 1, ξ 0, 0]

/-- Density-weighted pairing `⟨η, ξ⟩_ρ = ∫ ρ(x) Σₐ conj(ηₐ(x)) ξₐ(x) dx` of complex Lagrangian
displacement fields on `ℝ³`. -/
noncomputable def starCFSPairing (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (η ξ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) : ℂ :=
  ∫ x, (ρ x : ℂ) * ∑ a, (starRingEnd ℂ) (η x a) * ξ x a

/-- Rotating-frame normal mode `ξ(t) = e^{-iω_r t} ξ̂` of the linearized Euler–Poisson system of
a star rotating uniformly with angular velocity `Ω` about `ẑ`,
`ρ (∂_t² ξ + 2Ω ẑ × ∂_t ξ) + C ξ = 0`, i.e.
`-ω_r² ρ ξ̂ - 2iω_r Ω ρ (ẑ × ξ̂) + C ξ̂ = 0`, where `C` is the potential-energy operator. -/
def starCFSMode (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω ωr : ℝ)
    (C : (EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) : Prop :=
  ∀ x a, -((ωr : ℂ) ^ 2) * (ρ x : ℂ) * ξ x a -
    2 * Complex.I * (ωr : ℂ) * (Ω : ℂ) * (ρ x : ℂ) * starCFSZCross (ξ x) a + C ξ x a = 0

/-- Rotating-frame canonical energy of the mode,
`E_R = ½ (ω_r² ⟨ξ̂, ξ̂⟩_ρ + Re ∫ ⟨ξ̂, C ξ̂⟩ dx)` (where `C ξ̂` is already a force density). -/
noncomputable def starCFSRotEnergy (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (ωr : ℝ)
    (C : (EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) : ℝ :=
  (ωr ^ 2 * (starCFSPairing ρ ξ ξ).re +
    (∫ x, ∑ a, (starRingEnd ℂ) (ξ x a) * C ξ x a).re) / 2

/-- Canonical angular momentum of a mode with azimuthal number `m`,
`J_c = -Re ⟨∂_φ ξ, ρ (∂_t ξ + Ω ẑ × ξ)⟩` evaluated on `∂_φ ξ = imξ̂`, `∂_t ξ = -iω_r ξ̂`:
`J_c = m (ω_r ⟨ξ̂, ξ̂⟩_ρ + Re (i Ω ⟨ξ̂, ẑ × ξ̂⟩_ρ))`. -/
noncomputable def starCFSAngMomentum (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω ωr : ℝ) (m : ℤ)
    (ξ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) : ℝ :=
  m * (ωr * (starCFSPairing ρ ξ ξ).re +
    (Complex.I * (Ω : ℂ) * starCFSPairing ρ ξ (fun x => starCFSZCross (ξ x))).re)

end

/-- **Chandrasekhar–Friedman–Schutz instability criterion (mode relations).** Let a star with
density `ρ ≥ 0` rotate uniformly with angular velocity `Ω > 0`, let `C` be its potential-energy
operator, and let `ξ̂ ≠ 0` (finite norm) be a normal mode of azimuthal
number `m ≥ 1` with rotating-frame frequency `ω_r` and inertial frequency `ω = ω_r + mΩ`. Then
the rotating-frame canonical energy is `E_R = (ω_r/m) J_c`, the inertial canonical energy
`E_c = E_R + Ω J_c` equals `(ω/m) J_c`, and if `E_R > 0` and `ω(ω - mΩ) < 0` (retrograde in the
rotating frame, prograde in the inertial frame) then `E_c < 0`, so radiation reaction, which
cannot increase `E_c`, drives the mode unstable.

Chandrasekhar's Maclaurin-spheroid onset at `e ≈ 0.8127`, the radiation-reaction monotonicity of
`E_c`, and Friedman–Schutz's existence of such modes for all large `m` are not stated here.

Sources: S. Chandrasekhar, Phys. Rev. Lett. 24 (1970), 611,
<https://doi.org/10.1103/PhysRevLett.24.611>; J. L. Friedman and B. F. Schutz, "Secular
instability of rotating Newtonian stars", Astrophys. J. 222 (1978), 281–296,
<https://doi.org/10.1086/156143>; S. Chandrasekhar, *Ellipsoidal Figures of Equilibrium*
(Yale University Press, 1969). -/
public theorem_wanted chandrasekhar_friedman_schutz_criterion
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (Ω : ℝ) (hΩ : 0 < Ω)
    (C : (EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ) → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (m : ℤ) (hm : 1 ≤ m) (ωr : ℝ) (ξ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ)
    (hξ : Integrable (fun x => ρ x * ∑ a, ‖ξ x a‖ ^ 2))
    (hξ0 : 0 < (starCFSPairing ρ ξ ξ).re) (hmode : starCFSMode ρ Ω ωr C ξ) :
    let ω : ℝ := ωr + m * Ω
    let ER : ℝ := starCFSRotEnergy ρ ωr C ξ
    let Jc : ℝ := starCFSAngMomentum ρ Ω ωr m ξ
    ER = ωr / m * Jc ∧ ER + Ω * Jc = ω / m * Jc ∧
    (0 < ER → ω * (ω - m * Ω) < 0 → ER + Ω * Jc < 0)

end WantedExt.Physics.CompactStars
