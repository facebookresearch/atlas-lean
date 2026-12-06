/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Delayed mutual information under a von Mises phase ansatz -/

@[expose] public section

namespace WantedExt.Biology.DelayedMutualInformationWanted

open Filter MeasureTheory Set MetaMathlibExt
open scoped Topology

/-- Angle-length product measure on representatives `(0, 2π]` of each phase in
`ℝ / (2πℤ)`. Each phase class has exactly one such representative. The reference
measure is unnormalized Lebesgue measure in each angle, so a uniform marginal
has density `1 / (2π)`. -/
noncomputable def phasePairMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 (2 * Real.pi))).prod
    (volume.restrict (Ioc 0 (2 * Real.pi)))

/-- Density-based mutual information in nats. Supplying the joint density at lag
`d` gives delayed mutual information at that lag. The Bochner integral is
totalized; integrability is asserted in the wanted result. -/
noncomputable def delayedMutualInformation (p : ℝ → ℝ → ℝ)
    (pᵢ pⱼ : ℝ → ℝ) : ℝ :=
  ∫ z, p z.1 z.2 * Real.log (p z.1 z.2 / (pᵢ z.1 * pⱼ z.2)) ∂phasePairMeasure

/-- The lagged von Mises joint density with uniform common phase, concentration
`κ ≥ 0`, and locked offset `μ`, relative to angle-length measure. -/
noncomputable def vonMisesJointDensity (κ μ x y : ℝ) : ℝ :=
  Real.exp (κ * Real.cos (y - x - μ)) /
    ((2 * Real.pi) ^ 2 * modifiedBesselI 0 κ)

/-- The concentration formula for information sharing, using modified Bessel
functions of the first kind and the natural logarithm. -/
noncomputable def concentrationInformation (κ : ℝ) : ℝ :=
  κ * modifiedBesselI 1 κ / modifiedBesselI 0 κ - Real.log (modifiedBesselI 0 κ)

/-- For stationary oscillator phases with a freely drifting common phase, the
marginals are uniform. These consequences of stationarity and common-phase
drift are encoded by `hᵢ` and `hⱼ`; `p d` is the joint density of the first phase
at time `t` and the second at time `t + d`, in the angle representatives above.
Under the von Mises ansatz `hp`, delayed mutual information equals
`κ I₁(κ) / I₀(κ) - log I₀(κ)` for every real lag, and its integrand is integrable.

The concentration function vanishes at zero and is strictly increasing on
`[0, ∞)`. At zero its asymptotic equivalence to `κ² / 4` is taken through
positive concentrations, within the nonnegative domain. At infinity it is
asymptotically equivalent to `log(2πκ / exp(1)) / 2`; the additive error also
tends to zero. The last clause allows every offset at a fixed nonnegative
concentration. Thus network dynamics, coupling, topology, noise, and reference
state influence the information value only through the lagged concentration.

Source: C. Kirst, M. Timme and D. Battaglia, "Dynamic information routing in
complex networks", Nature Communications 7 (2016), 11061, Equation (4),
Supplementary Note 4 and Methods ("Analytic derivation of the dMI and dTE
curves"), https://doi.org/10.1038/ncomms11061. -/
theorem_wanted delayedMutualInformation_vonMises
    (κ : ℝ → ℝ) (μ : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (pᵢ pⱼ : ℝ → ℝ)
    (hκ : ∀ d : ℝ, 0 ≤ κ d)
    (hᵢ : ∀ x ∈ Ioc 0 (2 * Real.pi), pᵢ x = 1 / (2 * Real.pi))
    (hⱼ : ∀ y ∈ Ioc 0 (2 * Real.pi), pⱼ y = 1 / (2 * Real.pi))
    (hp : ∀ (d x y : ℝ), x ∈ Ioc 0 (2 * Real.pi) → y ∈ Ioc 0 (2 * Real.pi) →
      p d x y = vonMisesJointDensity (κ d) μ x y) :
    (∀ d : ℝ,
      Integrable (fun z : ℝ × ℝ =>
        p d z.1 z.2 * Real.log (p d z.1 z.2 / (pᵢ z.1 * pⱼ z.2))) phasePairMeasure ∧
      delayedMutualInformation (p d) pᵢ pⱼ = concentrationInformation (κ d)) ∧
    concentrationInformation 0 = 0 ∧
    StrictMonoOn concentrationInformation (Ici 0) ∧
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ)) concentrationInformation
      (fun k : ℝ => k ^ 2 / 4) ∧
    Asymptotics.IsEquivalent atTop concentrationInformation
      (fun k : ℝ => Real.log (2 * Real.pi * k / Real.exp 1) / 2) ∧
    Tendsto (fun k : ℝ =>
      concentrationInformation k - Real.log (2 * Real.pi * k / Real.exp 1) / 2)
      atTop (𝓝 0) ∧
    (∀ (k ν : ℝ), 0 ≤ k →
      delayedMutualInformation (vonMisesJointDensity k ν)
        (fun _ => 1 / (2 * Real.pi)) (fun _ => 1 / (2 * Real.pi)) =
          concentrationInformation k)

end WantedExt.Biology.DelayedMutualInformationWanted
