/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.StochasticIntegrodifferencePersistence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

/-! # Stationary-law threshold for a randomly varying river habitat -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set ContinuousKernel Integrodifference

namespace Integrodifference

/-- On a closed river interval `[l,h]` of positive length with its finite length measure,
let the environments be independent, identically distributed measurable random variables on
a probability space. For every environment `i`, the kernel `Kᵢ(x-y)` is continuous on the
habitat square, with uniform bounds `0 < k ≤ Kᵢ ≤ k'`. Scalar growth is continuous, zero
for nonpositive inputs, nonnegative, nondecreasing and bounded by a common positive `m`.
Per-capita growth strictly decreases on positive inputs, and tends uniformly over the
environments to the right derivative `Rᵢ` at zero. These derivatives have uniform positive
lower and finite upper bounds. Growth at `m k' (h-l)` has a uniform positive lower bound.
The kernel and growth evaluations are measurable in the environment, and one environment
dominates every nonlinear update on nonnegative profiles.

There is a positive deterministic `r`, the almost-sure limit of nth roots of linearized
product norms, and a stationary probability law on nonnegative profiles to which the laws
of the nonlinear populations converge weakly from every nonzero nonnegative continuous
profile. Stationarity means invariance under an independent update with the common
environment law. The stationary zero atom has mass zero or one: it has mass one for `r < 1`
(with almost-sure uniform extinction) and mass zero for `r > 1`. Almost surely, for every
such initial profile, both the unnormalized and initial-mass-normalized linear total mass
have nth-root limit `r`. No sign test is asserted at `r = 1`. Steps are indexed from zero.

Sources: J. Jacobsen, Y. Jin and M. A. Lewis, “Integrodifference models for persistence in
 temporally varying river environments”, J. Math. Biol. 70 (2015), 549–590, equations
(44)–(48), assumptions (C1)–(C3), Theorems 1–2, Appendices A.3–A.4,
https://doi.org/10.1007/s00285-014-0774-y. -/
public theorem_wanted persistence_threshold {A W : Type*} [MeasurableSpace A] [MeasurableSpace W]
    (p : ProbabilityMeasure W) (α : ℕ → W → A) (hα : ∀ t, Measurable (α t))
    (hind : iIndepFun α (p : Measure W)) (hlaw : ∀ t, p.map (α t) = p.map (α 0))
    (l h : ℝ) (hlh : l < h) (μ : Measure (Icc l h)) [IsFiniteMeasure μ]
    (hμ : μ = (volume : Measure ℝ).comap Subtype.val)
    (K : A → ℝ → ℝ) (f : A → C(ℝ, ℝ)) (R : A → ℝ)
    (hKc : ∀ i, Continuous (fun z : Icc l h × Icc l h => K i (z.1.val - z.2.val)))
    (hKm : ∀ x y : Icc l h, Measurable (fun i => K i (x.val - y.val)))
    (hfm : ∀ z, Measurable (fun i => f i z))
    (k k' m s S : ℝ) (hk : 0 < k) (hm : 0 < m) (hs : 0 < s)
    (hK : ∀ i (x y : Icc l h), K i (x.val - y.val) ∈ Icc k k')
    (hfzero : ∀ i z, z ≤ 0 → f i z = 0) (hfincr : ∀ i, Monotone (f i))
    (hfbound : ∀ i z, f i z ∈ Icc 0 m)
    (hperCapita : ∀ i, StrictAntiOn (fun z => f i z / z) (Ioi 0))
    (hderiv : ∀ i, HasDerivWithinAt (f i) (R i) (Ici 0) 0)
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ i z, 0 < z → z < δ → |f i z / z - R i| < ε)
    (hR : ∀ i, R i ∈ Icc s S) (hb : ∃ d > 0, ∀ i, d ≤ f i (m * k' * (h - l))) :
    let ker := fun i => (⟨_, hKc i⟩ : C(Icc l h × Icc l h, ℝ))
    let F := fun i => update μ (ker i) (f i)
    let P := fun ω => forwardProduct (fun t => R (α t ω) • integralOperator μ (ker (α t ω)))
    (∃ best, ∀ i u, 0 ≤ u → F i u ≤ F best u) →
    ∃ r > 0, ∃ ν : ProbabilityMeasure C(Icc l h, ℝ),
      (∀ᵐ ω ∂(p : Measure W), Tendsto (fun n => ‖P ω n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 r) ∧
        ∀ u : C(Icc l h, ℝ), 0 ≤ u → u ≠ 0 →
          let M := fun n => ∫ x, P ω n u x ∂μ
          Tendsto (fun n => M n ^ (n : ℝ)⁻¹) atTop (𝓝 r) ∧
          Tendsto (fun n => (M n / ∫ x, u x ∂μ) ^ (n : ℝ)⁻¹) atTop (𝓝 r)) ∧
      (ν : Measure C(Icc l h, ℝ)) {u | 0 ≤ u} = 1 ∧
      (((p.map (α 0) : Measure A).prod (ν : Measure C(Icc l h, ℝ))).map
        (fun z : A × C(Icc l h, ℝ) => F z.1 z.2)) = ν.toMeasure ∧
      (∀ u : C(Icc l h, ℝ), 0 ≤ u → u ≠ 0 → Tendsto
        (fun n => p.map (fun ω => population μ ker f (fun t => α t ω) u n)) atTop (𝓝 ν)) ∧
      (ν.toMeasure {0} = 0 ∨ ν.toMeasure {0} = 1) ∧
      (r < 1 → ν.toMeasure {0} = 1 ∧ ∀ u : C(Icc l h, ℝ), 0 ≤ u → u ≠ 0 →
        ∀ᵐ ω ∂(p : Measure W), Tendsto (population μ ker f (fun t => α t ω) u) atTop (𝓝 0)) ∧
      (1 < r → ν.toMeasure {0} = 0)

end Integrodifference
