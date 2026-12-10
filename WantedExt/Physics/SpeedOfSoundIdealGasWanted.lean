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
public import Mathlib.Analysis.Real.Sqrt
public import PhyslibExt.Chemistry.Thermodynamics.FirstLaw

open Filter Topology

namespace WantedExt.Physics

/-- Small adiabatic disturbances of a uniform ideal gas at rest satisfy the one-dimensional
wave equation with positive speed `c = √(γ p₀ / ρ₀) = √(γ R T₀ / M)`, where the constant
`γ = Cp / Cv > 1` and `M` is the molar mass. The gas is inviscid and non-conducting.
The hypotheses are the first-order continuity, momentum and adiabatic pressure-density
equations for `ρ = ρ₀ + ρ₁`, `p = p₀ + p₁` and velocity `u`; time is the first argument.
The adiabatic closure comes from `p ρ ^ (-γ)` being constant, equivalently the pressure-volume
invariant `Chemistry.Thermodynamics.adiabatic_invariant_pV` with `V ∝ 1 / ρ`.
The background equation of state uses one mole in volume `M / ρ₀`.
Positive `R`, absolute temperature `T₀`, molar mass and `Cv` specify the physical domain.

When all three fields are jointly C², each satisfies `f_tt = c² f_xx`.
For C¹ profiles `p₁(t,x) = P(x-ct)` and `u(t,x) = U(x-ct)`, the difference
`p₁ - ρ₀ c u` is constant. Equality `P = ρ₀ c U` at any one point makes this constant zero.
Vanishing ahead is expressed by both profiles tending to zero at +∞; in particular this
includes profiles that are identically zero beyond a wave front. A nonzero constant pressure
offset is a right-travelling solution that violates the impedance equality. A superposition
of nonconstant waves travelling in both directions can also violate it; both failures are
requested below as jointly C² solutions of the linearised system.
At fixed temperature the speed is independent of background pressure. Jointly C² solutions
of the same continuity and momentum equations with the isothermal closure
`p₁' = (p₀ / ρ₀) ρ₁'` satisfy the wave equation with the smaller speed `√(p₀ / ρ₀)`.

The source derives the displacement wave equation and the ideal-gas sound speed. It does not
prove the three-field adiabatic and isothermal implications in this form, the pressure–velocity
offset and its normalisations, or the two impedance counterexamples requested here.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, New Millennium Edition (Basic Books, 2010), Sections 47-3–47-5,
https://www.feynmanlectures.caltech.edu/I_47.html. -/
public theorem_wanted speedOfSound_idealGas
    (Cp Cv R T₀ M p₀ ρ₀ : ℝ)
    (hCv : 0 < Cv) (hR : 0 < R) (hT₀ : 0 < T₀) (hM : 0 < M)
    (hp₀ : 0 < p₀) (hρ₀ : 0 < ρ₀)
    (hγ : 1 < Chemistry.Thermodynamics.heatCapacityRatio Cp Cv)
    (hEOS : p₀ = Chemistry.Thermodynamics.idealGasP 1 R T₀ (M / ρ₀))
    (ρ₁ p₁ u : ℝ → ℝ → ℝ)
    (hContinuity : ∀ t x : ℝ,
      deriv (fun s => ρ₁ s x) t + ρ₀ * deriv (fun y => u t y) x = 0)
    (hMomentum : ∀ t x : ℝ,
      ρ₀ * deriv (fun s => u s x) t = -deriv (fun y => p₁ t y) x)
    (hAdiabatic : ∀ t x : ℝ,
      p₁ t x = (Chemistry.Thermodynamics.heatCapacityRatio Cp Cv * p₀ / ρ₀) * ρ₁ t x) :
    let γ := Chemistry.Thermodynamics.heatCapacityRatio Cp Cv
    let c := Real.sqrt (γ * p₀ / ρ₀)
    (0 < c ∧ c = Real.sqrt (γ * R * T₀ / M) ∧
      c ^ 2 = γ * p₀ / ρ₀ ∧ c ^ 2 = γ * R * T₀ / M ∧
      p₀ = ρ₀ * R * T₀ / M) ∧
    ((ContDiff ℝ 2 (fun q : ℝ × ℝ => ρ₁ q.1 q.2) ∧
      ContDiff ℝ 2 (fun q : ℝ × ℝ => p₁ q.1 q.2) ∧
      ContDiff ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2)) →
      ∀ f : ℝ → ℝ → ℝ, (f = ρ₁ ∨ f = p₁ ∨ f = u) → ∀ t x : ℝ,
        deriv (deriv (fun s => f s x)) t =
          c ^ 2 * deriv (deriv (fun y => f t y)) x) ∧
    (∀ P U : ℝ → ℝ, ContDiff ℝ 1 P → ContDiff ℝ 1 U →
      (∀ t x : ℝ, p₁ t x = P (x - c * t)) →
      (∀ t x : ℝ, u t x = U (x - c * t)) →
      (∃ k : ℝ, (∀ ξ : ℝ, P ξ - ρ₀ * c * U ξ = k) ∧
        ∀ t x : ℝ, p₁ t x - ρ₀ * c * u t x = k) ∧
      ((∃ ξ₀ : ℝ, P ξ₀ = ρ₀ * c * U ξ₀) →
        ∀ t x : ℝ, p₁ t x = ρ₀ * c * u t x) ∧
      (Tendsto P atTop (𝓝 0) → Tendsto U atTop (𝓝 0) →
        ∀ t x : ℝ, p₁ t x = ρ₀ * c * u t x)) ∧
    (∀ p₂ ρ₂ : ℝ, 0 < p₂ → 0 < ρ₂ →
      p₂ = Chemistry.Thermodynamics.idealGasP 1 R T₀ (M / ρ₂) →
      Real.sqrt (γ * p₂ / ρ₂) = c) ∧
    (0 < Real.sqrt (p₀ / ρ₀) ∧
      Real.sqrt (p₀ / ρ₀) = Real.sqrt (R * T₀ / M) ∧
      Real.sqrt (p₀ / ρ₀) < c) ∧
    (∀ (ρ₁' p₁' u' : ℝ → ℝ → ℝ)
      (hIsoDensity : ContDiff ℝ 2 (fun q : ℝ × ℝ => ρ₁' q.1 q.2))
      (hIsoPressure : ContDiff ℝ 2 (fun q : ℝ × ℝ => p₁' q.1 q.2))
      (hIsoVelocity : ContDiff ℝ 2 (fun q : ℝ × ℝ => u' q.1 q.2))
      (hIsoContinuity : ∀ t x : ℝ,
        deriv (fun s => ρ₁' s x) t + ρ₀ * deriv (fun y => u' t y) x = 0)
      (hIsoMomentum : ∀ t x : ℝ,
        ρ₀ * deriv (fun s => u' s x) t = -deriv (fun y => p₁' t y) x)
      (hIsothermal : ∀ t x : ℝ, p₁' t x = (p₀ / ρ₀) * ρ₁' t x),
      ∀ f : ℝ → ℝ → ℝ, (f = ρ₁' ∨ f = p₁' ∨ f = u') → ∀ t x : ℝ,
        deriv (deriv (fun s => f s x)) t =
          Real.sqrt (p₀ / ρ₀) ^ 2 * deriv (deriv (fun y => f t y)) x) ∧
    (∃ a : ℝ, a ≠ 0 ∧
      let ρOff : ℝ → ℝ → ℝ := fun _ _ => a / c ^ 2
      let pOff : ℝ → ℝ → ℝ := fun _ _ => a
      let uOff : ℝ → ℝ → ℝ := fun _ _ => 0
      (ContDiff ℝ 2 (fun q : ℝ × ℝ => ρOff q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => pOff q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => uOff q.1 q.2)) ∧
      (∀ t x : ℝ,
        deriv (fun s => ρOff s x) t + ρ₀ * deriv (fun y => uOff t y) x = 0) ∧
      (∀ t x : ℝ,
        ρ₀ * deriv (fun s => uOff s x) t = -deriv (fun y => pOff t y) x) ∧
      (∀ t x : ℝ, pOff t x = (γ * p₀ / ρ₀) * ρOff t x) ∧
      (∃ P U : ℝ → ℝ, ContDiff ℝ 1 P ∧ ContDiff ℝ 1 U ∧
        (∀ ξ : ℝ, P ξ = a) ∧ (∀ ξ : ℝ, U ξ = 0) ∧
        (∀ t x : ℝ, pOff t x = P (x - c * t)) ∧
        (∀ t x : ℝ, uOff t x = U (x - c * t))) ∧
      (∀ t x : ℝ, pOff t x ≠ ρ₀ * c * uOff t x)) ∧
    (∃ P Q : ℝ → ℝ, ContDiff ℝ 2 P ∧ ContDiff ℝ 2 Q ∧
      (∃ ξ η : ℝ, P ξ ≠ P η) ∧ (∃ ξ η : ℝ, Q ξ ≠ Q η) ∧
      let pBoth : ℝ → ℝ → ℝ := fun t x => P (x - c * t) + Q (x + c * t)
      let ρBoth : ℝ → ℝ → ℝ := fun t x => pBoth t x / c ^ 2
      let uBoth : ℝ → ℝ → ℝ := fun t x =>
        (P (x - c * t) - Q (x + c * t)) / (ρ₀ * c)
      (ContDiff ℝ 2 (fun q : ℝ × ℝ => ρBoth q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => pBoth q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => uBoth q.1 q.2)) ∧
      (∀ t x : ℝ,
        deriv (fun s => ρBoth s x) t + ρ₀ * deriv (fun y => uBoth t y) x = 0) ∧
      (∀ t x : ℝ,
        ρ₀ * deriv (fun s => uBoth s x) t = -deriv (fun y => pBoth t y) x) ∧
      (∀ t x : ℝ, pBoth t x = (γ * p₀ / ρ₀) * ρBoth t x) ∧
      (∃ t x : ℝ, pBoth t x ≠ ρ₀ * c * uBoth t x))

end WantedExt.Physics
