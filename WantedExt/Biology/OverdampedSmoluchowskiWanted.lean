/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.OverdampedSmoluchowskiWanted

open MeasureTheory

/-- The tilted potential `Ũ(x) = U(x) - F x`. -/
def tiltedPotential (U : ℝ → ℝ) (F x : ℝ) : ℝ :=
  U x - F * x

/-- The probability current `J = -(U' - F) P / γ - D ∂ₓP`. -/
noncomputable def probabilityCurrent (γ D F : ℝ) (U : ℝ → ℝ)
    (P : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(deriv U x - F) / γ * P x t - D * deriv (fun y => P y t) x

/-- For every `t ≥ 0`, `P(·, t)` is nonnegative, `L`-periodic and interval integrable on
`[0, L]`, and `∫₀ᴸ P(x, t) dx = 1`. -/
def IsReducedDensity (L : ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → (∀ x, 0 ≤ P x t) ∧ Function.Periodic (fun x => P x t) L ∧
    IntervalIntegrable (fun x => P x t) volume 0 L ∧ (∫ x in 0..L, P x t) = 1

/-- `P` is a reduced density (`IsReducedDensity L P`); for every `t > 0` the slice `P(·, t)` is
`C²`; and for every `x` and `t > 0`, `∂ₜP(x, t)` exists and equals `-∂ₓJ(x, t)`, where `J` is the
probability current for `γ, D, F, U`. The spatial derivatives use `deriv`, which is zero at a point
of nondifferentiability. -/
def IsSmoluchowskiSolution (L γ D F : ℝ) (U : ℝ → ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  IsReducedDensity L P ∧
    (∀ t, 0 < t → ContDiff ℝ 2 (fun x => P x t)) ∧
    ∀ x t, 0 < t → HasDerivAt (P x)
      (-deriv (fun y => probabilityCurrent γ D F U P y t) x) t

/-- The mean drift velocity `v(t) = ∫₀ᴸ (-(U'(x) - F)/γ) P(x, t) dx`: the drift coefficient
`-(U' - F)/γ` averaged against `P(·, t)` over one cell `[0, L]`. -/
noncomputable def meanDriftVelocity (L γ F : ℝ) (U : ℝ → ℝ)
    (P : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..L, -(deriv U x - F) / γ * P x t

/-- **Current identities and stationary drift in a periodic potential.**
For positive period `L`, friction `γ`, Boltzmann constant `kB` and temperature `T`, set
`D = kB T / γ` and `β = (kB T)⁻¹`. For any constant real force `F` and `C²`, `L`-periodic potential
`U`, a classical reduced solution obeys, for every `t > 0`, `∂ₜP = -∂ₓJ`, where
`J = -(U' - F) P / γ - D ∂ₓP = -D exp(-β Ũ) ∂ₓ(exp(β Ũ) P)` and `Ũ = U - F x`. Moreover `D > 0` and
`β = (γ D)⁻¹`. The current and drift integrands are interval integrable. If the time derivative of
the density vanishes at every positive time, the spatial derivative of the current vanishes, the
current has a single constant value `j`, and the mean drift is `v = L j`. No zero-current condition
is imposed.

This records the classical formulation: `C²` spatial slices and existing time derivatives on
`(0, ∞)` supply the regularity implicit in the differential equation; normalization is also
required at time zero. Sources: H. Risken, *The Fokker–Planck Equation*, 2nd ed. (1989), Ch. 11,
§§11.1–11.2, https://doi.org/10.1007/978-3-642-61544-3; P. Reimann, *Brownian motors: noisy
transport far from equilibrium*, Physics Reports 361 (2002), Sec. 2, Eqs. (2.14), (2.21)–(2.30)
and (2.34)–(2.35), https://doi.org/10.1016/S0370-1573(01)00081-3. -/
public theorem_wanted current_eq (L γ kB T D F : ℝ) (hL : 0 < L) (hγ : 0 < γ)
    (hkB : 0 < kB) (hT : 0 < T) (hD : D = kB * T / γ)
    (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U) (hperiod : Function.Periodic U L)
    (P : ℝ → ℝ → ℝ) (hP : IsSmoluchowskiSolution L γ D F U P) :
    let β : ℝ := (kB * T)⁻¹
    0 < D ∧ β = (γ * D)⁻¹ ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun x => probabilityCurrent γ D F U P x t) volume 0 L ∧
        IntervalIntegrable (fun x => -(deriv U x - F) / γ * P x t) volume 0 L) ∧
      (∀ x t, 0 < t →
        DifferentiableAt ℝ (fun y => Real.exp (β * tiltedPotential U F y) * P y t) x ∧
        probabilityCurrent γ D F U P x t =
          -D * Real.exp (-β * tiltedPotential U F x) *
            deriv (fun y => Real.exp (β * tiltedPotential U F y) * P y t) x) ∧
      ((∀ x t, 0 < t → deriv (P x) t = 0) →
        (∀ x t, 0 < t →
          HasDerivAt (fun y => probabilityCurrent γ D F U P y t) 0 x) ∧
        ∃ j : ℝ, (∀ x t, 0 < t → probabilityCurrent γ D F U P x t = j) ∧
          ∀ t, 0 < t → meanDriftVelocity L γ F U P t = L * j)

end WantedExt.Biology.OverdampedSmoluchowskiWanted
