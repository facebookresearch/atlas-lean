/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Transport.IdealReactorResidenceTimes

@[expose] public section

open Engineering.Process.CSTR MeasureTheory ProbabilityTheory

namespace Chemistry.Transport.IdealReactorResidenceTimesWanted

/-- **Residence-time distributions of the ideal stirred tank and plug-flow reactor.**
Let `V > 0` be the swept volume and `Q > 0` the constant volumetric flowrate, with
`τ = V / Q`. For every disconnected dead volume `V_dead ≥ 0`, the total volume is
`V + V_dead`, but both residence-time laws and their means depend only on `V` and `Q`.
In particular, `V = 2`, `V_dead = 3`, `Q = 1` gives mean `2`, not total volume `5`.

For a perfectly mixed tank of constant density, with no initial tracer and no tracer
reaction or loss, a constant inlet step `cin > 0` gives the exponential CDF after
normalizing the outlet concentration by `cin` and extending it by zero to negative times.
The residence-time law has rate `τ⁻¹` and Lebesgue density
`τ⁻¹ * exp (-θ / τ)` for `θ ≥ 0`, including zero, and zero for `θ < 0`.
For ideal plug flow without dispersion or bypass, every feed element traverses the
entire swept volume, `Q * T ω = V`. Under any probability measure on feed elements,
its time equals `τ` and its law is `Measure.dirac τ`. The right-continuous CDF is zero
below `τ` and one at and above `τ`; this law has no Lebesgue density. Both means equal `τ`.
No separate measurability hypothesis on `T` is needed, since the traversal condition
forces it to be constant.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design
Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill
Publishing, §8.2.3, Eq. 8.10 and its mean (pp. 437–438), and §8.2.4, the moving
tracer front and Eq. 8.15 (pp. 438–440),
https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/.
The value one at the plug-flow atom uses the right-continuous convention.
The proposition specializes `Chemistry.Transport.ideal_reactor_residence_time_laws`. -/
public theorem_wanted ideal_reactor_residence_time_laws {V Q : ℝ}
    (hV : 0 < V) (hQ : 0 < Q) (V_dead : ℝ) (_hdead : 0 ≤ V_dead) :
    let τ := V / Q
    let μ := expMeasure τ⁻¹
    let ν := Measure.dirac τ
    IsProbabilityMeasure μ ∧
      (∀ cin : ℝ, 0 < cin →
        (fun t ↦ if 0 ≤ t then solution V Q 0 cin 0 t / cin else 0) = (cdf μ : ℝ → ℝ)) ∧
      μ = volume.withDensity (fun t ↦ ENNReal.ofReal (exponentialPDFReal τ⁻¹ t)) ∧
      (∀ θ, exponentialPDFReal τ⁻¹ θ = if 0 ≤ θ then τ⁻¹ * Real.exp (-θ / τ) else 0) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ),
        (∀ ω, Q * T ω = V) → (∀ ω, T ω = τ) ∧ HasLaw T ν P) ∧
      (∀ θ, cdf ν θ = if θ < τ then 0 else 1) ∧
      ¬ ν ≪ volume ∧ (∫ θ, θ ∂μ) = τ ∧ (∫ θ, θ ∂ν) = τ

end Chemistry.Transport.IdealReactorResidenceTimesWanted
