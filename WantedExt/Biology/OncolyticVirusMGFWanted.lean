/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.OncolyticVirusMGFWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- The measure with Lebesgue density `f` on the susceptibility support `B`. -/
noncomputable def densityLaw (B : Set ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict B).withDensity (fun β => ENNReal.ofReal (f β))

/-- Mean susceptibility computed from the independently supplied cell density and total. -/
noncomputable def meanSusceptibility (B : Set ℝ) (x : ℝ → ℝ → ℝ)
    (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ β in B, β * x t β) / X t

/-- Exact MGF reduction of the heterogeneous oncolytic-virus model of G. P. Karev,
A. S. Novozhilov and E. V. Koonin, "Mathematical modeling of tumor therapy with
oncolytic viruses: effects of parametric heterogeneity on cell dynamics",
Biology Direct 1 (2006), 30, equations (1)–(6) and the gamma-distribution example,
https://doi.org/10.1186/1745-6150-1-30.

The density `x` is an independently supplied classical solution of the heterogeneous
model. `X` is its integral, `Y` is the infected population, and `q` satisfies its
auxiliary initial-value problem. The initial density is nonnegative and normalized
on a measurable support in `[0, ∞)`. The population denominator stays positive.
Time derivatives are within `[0, ∞)`, hence right derivatives at the initial time.
Density identities hold pointwise on `B`.

The ordinary MGF derivatives are interpreted where the initial MGF is finite in a
neighborhood of zero; `hmgf` expresses this local exponential integrability. This
also supplies the finite first and second moments needed for the mean and variance.
No analyticity hypothesis or formula for the solution is assumed. The final
conditional refinement gives the shifted-gamma law and its persistence limit. -/
public theorem_wanted mgf_reduction
    (B : Set ℝ) (p₀ : ℝ → ℝ) (x : ℝ → ℝ → ℝ)
    (X Y q : ℝ → ℝ) (X₀ γ δ : ℝ)
    (hB : MeasurableSet B) (hB_nonneg : B ⊆ Ici 0)
    (hp₀_nonneg : ∀ β ∈ B, 0 ≤ p₀ β)
    (hp₀_integrable : Integrable p₀ (volume.restrict B))
    (hp₀_mass : (∫ β in B, p₀ β) = 1)
    (hX₀ : 0 < X₀) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hmgf : (0 : ℝ) ∈ interior (integrableExpSet id (densityLaw B p₀)))
    (hX_continuous : ContinuousOn X (Ici 0))
    (hY_nonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hpopulation_pos : ∀ t ≥ 0, 0 < X t + Y t)
    (hX_total : ∀ t ≥ 0, X t = ∫ β in B, x t β)
    (hx_initial : ∀ β ∈ B, x 0 β = X₀ * p₀ β)
    (hx_evolution : ∀ β ∈ B, ∀ t ≥ 0,
      HasDerivWithinAt (fun u => x u β)
        (x t β * (1 - X t - Y t) - β * x t β * Y t / (X t + Y t))
        (Ici 0) t)
    (hY_evolution : ∀ t ≥ 0,
      HasDerivWithinAt Y
        (γ * Y t * (1 - X t - Y t) +
          meanSusceptibility B x X t * X t * Y t / (X t + Y t) - δ * Y t)
        (Ici 0) t)
    (hq_initial : q 0 = 0)
    (hq_evolution : ∀ t ≥ 0,
      HasDerivWithinAt q (-Y t / (X t + Y t)) (Ici 0) t) :
    let μ₀ := densityLaw B p₀
    let M := mgf id μ₀
    let E := meanSusceptibility B x X
    let ν := fun t => densityLaw B (fun β => x t β / X t)
    (∀ l : ℝ, M l = ∫ β in B, Real.exp (l * β) * p₀ β) ∧
    (∀ t ≥ 0,
      0 < X t ∧ 0 < M (q t) ∧
      E t = deriv M (q t) / M (q t) ∧
      E t = deriv (cgf id μ₀) (q t) ∧
      HasDerivWithinAt X
        (X t * (1 - X t - Y t) -
          deriv (cgf id μ₀) (q t) * X t * Y t / (X t + Y t)) (Ici 0) t ∧
      HasDerivWithinAt Y
        (γ * Y t * (1 - X t - Y t) +
          deriv (cgf id μ₀) (q t) * X t * Y t / (X t + Y t) - δ * Y t)
        (Ici 0) t ∧
      HasDerivWithinAt q (-Y t / (X t + Y t)) (Ici 0) t ∧
      (∀ β ∈ B,
        x t β = X₀ * p₀ β * Real.exp (β * q t) *
          Real.exp (∫ u in (0 : ℝ)..t, (1 - X u - Y u))) ∧
      (∀ β ∈ B, x t β / X t = p₀ β * Real.exp (β * q t) / M (q t)) ∧
      IsProbabilityMeasure (ν t) ∧
      ν t = μ₀.tilted (fun β => q t * β) ∧
      HasDerivWithinAt E
        (variance id (ν t) * (-Y t / (X t + Y t))) (Ici 0) t ∧
      derivWithin E (Ici 0) t = variance id (ν t) * derivWithin q (Ici 0) t ∧
      derivWithin E (Ici 0) t ≤ 0) ∧
    AntitoneOn E (Ici 0) ∧
    (∀ (k s η : ℝ), 0 < k → 0 < s → 0 ≤ η →
      μ₀ = Measure.map (fun β : ℝ => η + β) (gammaMeasure k s) →
      (∀ t ≥ 0,
        0 < s - q t ∧
        ν t = Measure.map (fun β : ℝ => η + β) (gammaMeasure k (s - q t)) ∧
        E t = η + k / (s - q t)) ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ t ≥ 0, c ≤ Y t) →
        Tendsto q atTop atBot ∧ Tendsto E atTop (𝓝 η)))

end WantedExt.Biology.OncolyticVirusMGFWanted
