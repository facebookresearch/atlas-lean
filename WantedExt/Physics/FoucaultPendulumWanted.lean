/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.RotatingFrameAcceleration
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped Matrix

namespace WantedExt.Physics

private theorem foucault_force_balance (ω v a r f : Fin 3 → ℝ)
    (hforce : (a + ω ⨯₃ v) + ω ⨯₃ (v + ω ⨯₃ r) = f + ω ⨯₃ (ω ⨯₃ r)) :
    a + 2 • (ω ⨯₃ v) = f := by
  rw [EarthScience.rotating_acceleration_decomposition] at hforce
  exact add_right_cancel hforce

/-- Small-amplitude Foucault pendulum equations in east/north/up coordinates, with the origin
at the hanging equilibrium and the fixed suspension point at `(0, 0, ℓ)`. The mass `m`, cable
length `ℓ`, effective gravity `g`, and constant Earth rotation rate `Ω` are positive;
`ω₀ = √(g / ℓ)` and the rotation vector is `Ω (0, cos λ, sin λ)`.

The model makes explicit the differentiability, force balance, and lower cable branch implicit
in the physical statement. It applies on any open time domain. The cable is massless and
inextensible. Gravity is the constant effective gravity after absorbing the centrifugal term;
the transport-form force law uses `EarthScience.rotating_acceleration_decomposition`, with
that term cancelled on both sides. There are no drag or suspension forces.

A single positive constant, independent of latitude, time, the motion, and the physical
parameters, bounds the vertical displacement by `C ε² ℓ`, the relative tension correction by
`C (ε² + ε Ω / ω₀)`, and both horizontal remainders by
`C (ε³ ω₀² ℓ + ε² Ω ω₀ ℓ)`, for `0 ≤ ε ≤ 1/2` and the stated horizontal position and velocity
bounds. These quantitative bounds express the page's uniform big-O claims. The retained
restoring and Coriolis terms have the stated first-order bounds. The horizontal rotation
component occurs only in the vertical Coriolis force and the higher-order vertical-velocity
correction to the east equation. For `ζ = x + i y`, the complex equation has residual
`Rₓ + i Rᵧ`, with the same order bound; discarding this residual gives the homogeneous equation
to first order. The coupling vanishes at the equator and is `±2 Ω` at the poles.
Amplitude-dependent precession of elliptical spherical-pendulum orbits is outside the retained
approximation.

Sources: L. Foucault, *Démonstration physique du mouvement de rotation de la Terre au moyen du
pendule*, Comptes rendus hebdomadaires des séances de l'Académie des sciences 32, 135–138 (1851);
R. Fitzpatrick, *Newtonian Dynamics*, PHY 336K lecture notes, University of Texas at Austin,
[Foucault Pendulum](https://farside.ph.utexas.edu/teaching/336k/lectures/node59.html),
Eqs. (438)–(445). -/
public theorem_wanted foucault_pendulum_small_amplitude :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ℓ g Ω m ε lat : ℝ) (hℓ : 0 < ℓ) (hg : 0 < g) (hΩ : 0 < Ω) (hm : 0 < m)
      (hε : 0 ≤ ε) (hε_small : ε ≤ 1 / 2)
      (hlat : -(Real.pi / 2) ≤ lat ∧ lat ≤ Real.pi / 2)
      (J : Set ℝ) (hJ : IsOpen J)
      (r v a : ℝ → Fin 3 → ℝ) (T : ℝ → ℝ)
      (hr : ∀ t ∈ J, HasDerivAt r (v t) t)
      (hv : ∀ t ∈ J, HasDerivAt v (a t) t)
      (hcable : ∀ t ∈ J, (r t 0) ^ 2 + (r t 1) ^ 2 + (r t 2 - ℓ) ^ 2 = ℓ ^ 2)
      (hhang : ∀ t ∈ J, r t 2 < ℓ)
      (hT : ∀ t ∈ J, 0 ≤ T t),
    let ω₀ := Real.sqrt (g / ℓ)
    let ω : Fin 3 → ℝ := ![0, Ω * Real.cos lat, Ω * Real.sin lat]
    ∀ (hposition : ∀ t ∈ J, |r t 0| ≤ ε * ℓ ∧ |r t 1| ≤ ε * ℓ)
      (hvelocity : ∀ t ∈ J,
        |v t 0| ≤ ε * ω₀ * ℓ ∧ |v t 1| ≤ ε * ω₀ * ℓ)
      (hforce : ∀ t ∈ J,
        (a t + ω ⨯₃ v t) + ω ⨯₃ (v t + ω ⨯₃ r t) =
          ![0, 0, -g] - (T t / (m * ℓ)) • (r t - ![0, 0, ℓ]) +
            ω ⨯₃ (ω ⨯₃ r t)),
    let hbalance : ∀ t ∈ J,
        a t + 2 • (ω ⨯₃ v t) = ![0, 0, -g] - (T t / (m * ℓ)) • (r t - ![0, 0, ℓ]) :=
      fun t ht => foucault_force_balance ω (v t) (a t) (r t)
        (![0, 0, -g] - (T t / (m * ℓ)) • (r t - ![0, 0, ℓ])) (hforce t ht)
    let Rₓ : ℝ → ℝ := fun t =>
      -(T t / (m * ℓ) - ω₀ ^ 2) * r t 0 - 2 * Ω * Real.cos lat * v t 2
    let Rᵧ : ℝ → ℝ := fun t => -(T t / (m * ℓ) - ω₀ ^ 2) * r t 1
    let E := ε ^ 3 * ω₀ ^ 2 * ℓ + ε ^ 2 * Ω * ω₀ * ℓ
    let ζ : ℝ → ℂ := fun t => (r t 0 : ℂ) + Complex.I * (r t 1 : ℂ)
    ∀ t (ht : t ∈ J),
      let _ := hbalance t ht
      |r t 2| ≤ C * ε ^ 2 * ℓ ∧
      |T t / (m * g) - 1| ≤ C * (ε ^ 2 + ε * Ω / ω₀) ∧
      a t 0 = -ω₀ ^ 2 * r t 0 + 2 * Ω * Real.sin lat * v t 1 + Rₓ t ∧
      a t 1 = -ω₀ ^ 2 * r t 1 - 2 * Ω * Real.sin lat * v t 0 + Rᵧ t ∧
      |Rₓ t| ≤ C * E ∧ |Rᵧ t| ≤ C * E ∧
      (∀ j : Fin 2, |ω₀ ^ 2 * r t j.castSucc| ≤ ε * ω₀ ^ 2 * ℓ) ∧
      (∀ j : Fin 2, |2 * Ω * Real.sin lat * v t j.castSucc| ≤ 2 * ε * Ω * ω₀ * ℓ) ∧
      |v t 2| ≤ C * ε ^ 2 * ω₀ * ℓ ∧
      (-2 • (ω ⨯₃ v t)) =
        ![2 * Ω * Real.sin lat * v t 1 - 2 * Ω * Real.cos lat * v t 2,
          -2 * Ω * Real.sin lat * v t 0, 2 * Ω * Real.cos lat * v t 0] ∧
      |2 * Ω * Real.cos lat * v t 2| ≤ C * ε ^ 2 * Ω * ω₀ * ℓ ∧
      deriv (deriv ζ) t + (2 * Complex.I * (Ω * Real.sin lat : ℝ)) * deriv ζ t +
        (ω₀ ^ 2 : ℝ) * ζ t = (Rₓ t : ℂ) + Complex.I * (Rᵧ t : ℂ) ∧
      ‖(Rₓ t : ℂ) + Complex.I * (Rᵧ t : ℂ)‖ ≤ C * E ∧
      2 * Ω * Real.sin 0 = 0 ∧
      2 * Ω * Real.sin (Real.pi / 2) = 2 * Ω ∧
      2 * Ω * Real.sin (-(Real.pi / 2)) = -(2 * Ω)

end WantedExt.Physics
