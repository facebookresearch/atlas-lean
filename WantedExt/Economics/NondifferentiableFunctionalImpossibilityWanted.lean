/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Filter Topology
open scoped Matrix ENNReal

namespace WantedExt.Economics.NondifferentiableFunctionalImpossibility

noncomputable def iidSample (𝒴 : Type*) [MeasurableSpace 𝒴] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴)
    (θ₀ h : EuclideanSpace ℝ (Fin k)) (n : ℕ) :
    ProbabilityMeasure (Fin n → 𝒴) :=
  ⟨Measure.pi (fun _ : Fin n => (P (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • h) : Measure 𝒴)),
    inferInstance⟩

def HasLimitLaw (𝒴 : Type*) [MeasurableSpace 𝒴] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴)
    (θ₀ : EuclideanSpace ℝ (Fin k)) (κ : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : ∀ n, (Fin n → 𝒴) → ℝ) (h : EuclideanSpace ℝ (Fin k))
    (L : ProbabilityMeasure ℝ) : Prop :=
  Tendsto (fun n => (iidSample 𝒴 P θ₀ h n).map
    (fun ω => Real.sqrt (n : ℝ) * (T n ω - κ (θ₀ + (Real.sqrt (n : ℝ))⁻¹ • h))))
    atTop (𝓝 L)

/-- Under differentiability in quadratic mean at `θ₀` with nonsingular Fisher information
(Assumption 1) and one-sided directional derivatives of `κ` in every direction
(Assumption 2), if the directional-derivative map `κdot` is not linear in `h`, then:
(1) no estimator sequence is locally asymptotically unbiased for `κ`;
(2) no estimator sequence is regular for `κ`;
(3) for every `α ∈ (0, 1)`, no locally asymptotically `α`-quantile unbiased estimator
sequence has `√n (Tₙ - κ(θ₀))` converging weakly under `θ₀` to a law whose distribution
function has a positive derivative at `0`.
Here `P` and `κ` are total maps on `ℝᵏ` extending the model on `Θ`; `iidSample` is the
i.i.d. product law at the local parameter `θ₀ + h / √n`; measurability of the score and
the estimators and finiteness of the Fisher information and of the limit-law means are the
source's standard conditions.

Source: K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable
functionals", *Econometrica* 80(4), 1769–1790 (2012), Theorem 2 (with Assumptions 1–2
and the estimator properties of §3.1). https://doi.org/10.3982/ECTA8681 -/
public theorem_wanted no_unbiased_or_regular_estimator_of_nondifferentiable
    {k : ℕ} (𝒴 : Type*) [MeasurableSpace 𝒴]
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (hΘ : IsOpen Θ)
    (θ₀ : EuclideanSpace ℝ (Fin k)) (hθ₀ : θ₀ ∈ Θ)
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴)
    (s : 𝒴 → EuclideanSpace ℝ (Fin k)) (hs : Measurable s)
    (hInt : ∀ i j : Fin k,
      Integrable (fun y => (s y) i * (s y) j) (P θ₀ : Measure 𝒴))
    (hFisher : Matrix.det
      (fun i j => ∫ y, (s y) i * (s y) j ∂(P θ₀ : Measure 𝒴)) ≠ 0)
    (hDQM : Tendsto (fun h : EuclideanSpace ℝ (Fin k) =>
      let ν : Measure 𝒴 := (P (θ₀ + h) : Measure 𝒴) + (P θ₀ : Measure 𝒴)
      let pₕ : 𝒴 → ℝ := fun y => ((P (θ₀ + h) : Measure 𝒴).rnDeriv ν y).toReal
      let p₀ : 𝒴 → ℝ := fun y => ((P θ₀ : Measure 𝒴).rnDeriv ν y).toReal
      (∫⁻ y, ENNReal.ofReal ((Real.sqrt (pₕ y) - Real.sqrt (p₀ y) -
        (1 / 2 : ℝ) * dotProduct h (s y) * Real.sqrt (p₀ y)) ^ 2) ∂ν)
        / ENNReal.ofReal (‖h‖ ^ 2)) (𝓝[≠] 0) (𝓝 0))
    (κ : EuclideanSpace ℝ (Fin k) → ℝ)
    (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (hdir : ∀ h : EuclideanSpace ℝ (Fin k),
      Tendsto (fun t : ℝ => (κ (θ₀ + t • h) - κ θ₀) / t) (𝓝[>] 0) (𝓝 (κdot h)))
    (hNonlin : ¬ ∃ c : EuclideanSpace ℝ (Fin k),
      ∀ h, κdot h = dotProduct c h) :
    (¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ)
        (L : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure ℝ),
      (∀ n, Measurable (T n)) ∧
      (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h (L h)) ∧
      (∀ h, Integrable (fun x : ℝ => x) (L h : Measure ℝ)) ∧
      (∀ h, ∫ x, x ∂(L h : Measure ℝ) = 0)) ∧
    (¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ) (L : ProbabilityMeasure ℝ),
      (∀ n, Measurable (T n)) ∧
      (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h L)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      ¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ)
        (L : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure ℝ)
        (L₀ : ProbabilityMeasure ℝ),
        (∀ n, Measurable (T n)) ∧
        (∀ h, HasLimitLaw 𝒴 P θ₀ κ T h (L h)) ∧
        (∀ h, (L h : Measure ℝ) (Set.Iic 0) = ENNReal.ofReal α) ∧
        Tendsto (fun n => (iidSample 𝒴 P θ₀ 0 n).map
          (fun ω => Real.sqrt (n : ℝ) * (T n ω - κ θ₀))) atTop (𝓝 L₀) ∧
        ∃ F' : ℝ, 0 < F' ∧
          HasDerivAt (fun x : ℝ => ((L₀ : Measure ℝ) (Set.Iic x)).toReal) F' 0)

end WantedExt.Economics.NondifferentiableFunctionalImpossibility
