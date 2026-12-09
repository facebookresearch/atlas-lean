/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Kinetics.ExitAgeDistribution
public import PhyslibExt.FluidDynamics.LaminarFlowPorts
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exit-age law of laminar pipe flow without diffusion -/

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Chemistry

/-- **Exit-age law of laminar pipe flow without diffusion.** For a straight circular pipe of
radius `R > 0` and length `L > 0` carrying steady, fully developed Poiseuille flow with
cross-sectional mean axial velocity `U > 0`, identified with the existing pipe flow by `hU`
(instantiate with `FlowCoordinateBernoulli.pipeMeanVelocity_eq`, so `U = G * R ^ 2 / (8 * μ)`),
the axial velocity at radius `r` is `u r = 2 * U * (1 - r ^ 2 / R ^ 2)`. The fastest material,
on the axis, travels at twice the mean velocity and first emerges after half the nominal
residence time `τ = L / U`; travel times near the wall are unbounded, and the zero-speed wall
itself carries no flow.

With a uniform tracer concentration in an instantaneous inlet pulse and no axial or transverse
diffusion, each fluid element stays on its streamline, so the flow-weighted exit-time
distribution is the pushforward of flow fractions along the travel-time map `T r = L / u r`:
`outletFlow` weights radius `r` by the ring flow `2 * π * r * u r`, its normalization `P` is
the entering-flow fraction, and the exit-age law `μm = P.map T` is the probability measure of
`MathlibExt.Chemistry.exitAgeDistribution_steadyFlow` for this `outletFlow` and `T`, with `E`
as its ordinary density. For `t ≥ τ / 2` a streamline has exited by `t` exactly when
`r ^ 2 / R ^ 2 ≤ 1 - τ / (2 * t)`, and with `s = r ^ 2 / R ^ 2` each ring contributes the
fraction `2 * (1 - s)` of the entering flow: the normalized flow pushed along `s` has density
`w`, and the flow density at `r` is `w (r ^ 2 / R ^ 2)` times the Jacobian `2 * r / R ^ 2`.
Its cumulative law is `F t = 0` below `τ / 2` and `1 - τ ^ 2 / (4 * t ^ 2)` above: both the
flow-weighted exited fraction and the integral of `w` give `F`. One density version is `0`
below `τ / 2` and `τ ^ 2 / (2 * t ^ 3)` above, with the value at the cutoff immaterial (it
differs from the closed version only on the null singleton `{τ / 2}`). Its mean is `τ`, both
as the integral of `t * E t` and as the mean of the exit-age law `μm`. Uniform area weighting
gives the different law `1 - τ / (2 * t)`, derived here as the pushforward of the area
fraction along the same travel times.

Travel times are stated on `Ico 0 R`, excluding the never-exiting wall; integrability of `E`
and `t * E t`, omitted by the terse page, is stated explicitly.

Sources:
- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed.,
[Chapter 16, Residence Time Distributions of Chemical Reactors](https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf),
§16.4.3, Laminar-Flow Reactor, and Figure 16-9. -/
public theorem_wanted laminarPipe_exitAge {μ R : ℝ} (G U L z : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hL : 0 < L) (hUpos : 0 < U)
    (hU : FlowCoordinateBernoulli.pipeMeanVelocity G μ R z = U) :
    let τ : ℝ := L / U
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
      (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2
    let T : ℝ → ℝ := fun r => L / u r
    let outletFlow : Measure ℝ :=
      (volume.restrict (Ico 0 R)).withDensity
        (fun r => ENNReal.ofReal (2 * Real.pi * r * u r))
    let P : Measure ℝ := (outletFlow univ)⁻¹ • outletFlow
    let flowFrac : Measure ℝ := (volume.restrict (Ico 0 R)).withDensity
      (fun r => ENNReal.ofReal (u r * 2 * r / (R ^ 2 * U)))
    let areaFrac : Measure ℝ := (volume.restrict (Ico 0 R)).withDensity
      (fun r => ENNReal.ofReal (2 * r / R ^ 2))
    let μm : Measure ℝ := P.map T
    let w : ℝ → ℝ := fun s => 2 * (1 - s)
    let a : ℝ → ℝ := fun t => 1 - τ / (2 * t)
    let F : ℝ → ℝ := fun t => if t < τ / 2 then 0 else 1 - τ ^ 2 / (4 * t ^ 2)
    let E : ℝ → ℝ := fun t => if τ / 2 < t then τ ^ 2 / (2 * t ^ 3) else 0
    let Farea : ℝ → ℝ := fun t => if t < τ / 2 then 0 else 1 - τ / (2 * t)
    let ν : Measure ℝ := volume.restrict (Ici 0)
    (∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2)) ∧
      (u 0 = 2 * U ∧ L / u 0 = τ / 2 ∧ ∀ r ∈ Icc 0 R, u r ≤ 2 * U) ∧
      (u R = 0 ∧ w 1 = 0) ∧
      (∀ r ∈ Ico 0 R, 0 < u r) ∧
      (∀ t : ℝ, τ / 2 ≤ t → ∀ r ∈ Ico 0 R, T r ≤ t ↔ r ^ 2 / R ^ 2 ≤ a t) ∧
      (∀ B : ℝ, ∃ r ∈ Ico 0 R, B < T r) ∧
      (outletFlow univ).toReal = Real.pi * R ^ 2 * U ∧
      (P = flowFrac ∧ IsProbabilityMeasure P) ∧
      (∀ r ∈ Ico 0 R,
        u r * 2 * r / (R ^ 2 * U) = w (r ^ 2 / R ^ 2) * (2 * r / R ^ 2)) ∧
      (flowFrac.map (fun r => r ^ 2 / R ^ 2) =
        (volume.restrict (Icc (0 : ℝ) 1)).withDensity
          (fun s => ENNReal.ofReal (w s))) ∧
      (∀ t : ℝ, τ / 2 ≤ t →
        F t = ∫ r in {q ∈ Ico 0 R | T q ≤ t}, u r * 2 * r / (R ^ 2 * U)) ∧
      (∀ t : ℝ, τ / 2 ≤ t → F t = ∫ s in Icc 0 (a t), w s) ∧
      ((∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s) ∧ (∫ s in Icc (0 : ℝ) 1, w s) = 1) ∧
      ((∀ t : ℝ, τ / 2 < t → E t = τ ^ 2 / (2 * t ^ 3)) ∧
        (∀ t : ℝ, t < τ / 2 → E t = 0)) ∧
      (Integrable E ν ∧ (∫ t in Ici 0, E t) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
      (E =ᵐ[ν] fun t => if τ / 2 ≤ t then τ ^ 2 / (2 * t ^ 3) else 0) ∧
      (Integrable (fun t => t * E t) ν ∧ (∫ t in Ici 0, t * E t) = τ) ∧
      (IsProbabilityMeasure μm ∧ (cdf μm : ℝ → ℝ) = F ∧
        μm = ν.withDensity (fun t => ENNReal.ofReal (E t)) ∧ (∫ t, t ∂μm) = τ) ∧
      (IsProbabilityMeasure areaFrac ∧ (cdf (areaFrac.map T) : ℝ → ℝ) = Farea) ∧
      (∀ t : ℝ, τ / 2 < t → Farea t < F t)

end WantedExt.Chemistry
