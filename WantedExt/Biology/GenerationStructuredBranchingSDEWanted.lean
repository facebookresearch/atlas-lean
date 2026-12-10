/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Transcriptomics.GenerationStructuredBranchingSDE
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

namespace WantedExt.Biology.GenerationStructuredBranchingSDEWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **Generation-structured master equation, Proposition 5.** Let `P` and the founder law `μ₀` be
probability measures, `τ ≥ 0`, each `Ψ t` differentiable with `(t, x) ↦ ∇Ψ t x` measurable and
`∇Ψ t` Lipschitz with one constant for all `t`, and the rates `b`, `d` measurable and nonnegative
with `b + d` bounded above. For an independently driven binary branching gradient SDE realization
(`IsBranchingSDE`), the expected counting measures of the generations are finite and satisfy the
weak generation equations, with zero negative generation and founder law in generation zero. Their
sum, the total intensity, is finite and satisfies the total-intensity equation with reaction
coefficient `b - d`. The weak equations are stated in time-integrated form for compactly supported
`C²` tests; intensity pairings hold for every bounded measurable test. Measurability and the
existence of the pathwise drift integrals are explicit in the stochastic realization, without
assuming smooth densities or normalizing the intensities.

E. Ventre, A. Forrow, N. Gadhiwala, P. Chakraborty, O. Angel and G. Schiebinger,
"Trajectory inference for a branching SDE model of cell differentiation via lineage tracing",
Journal of Mathematical Biology 92(5) (2026), 68, DOI 10.1007/s00285-026-02375-5,
Section 2 and Section 3.1, equations (9)–(12), Proposition 5. -/
public theorem_wanted generation_structured_master_equation
    (g : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ : Measure (State g)) [IsProbabilityMeasure μ₀]
    (Ψ b d : ℝ≥0 → State g → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hΨ : ∀ t, Differentiable ℝ (Ψ t))
    (hgrad : Measurable (fun p : ℝ≥0 × State g => gradient (Ψ p.1) p.2))
    (hLip : ∃ K : ℝ≥0, ∀ t, LipschitzWith K (gradient (Ψ t)))
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    (hrates : ∀ t x, 0 ≤ b t x ∧ 0 ≤ d t x)
    (hbound : ∃ C : ℝ, ∀ t x, b t x + d t x ≤ C)
    (D : Drivers g Ω) (G : Genealogy g Ω)
    (hmodel : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    (∀ (t : ℝ≥0) (m : ℕ), IsFiniteMeasure (intensity P G t (m : ℤ))) ∧
    (∀ (t : ℝ≥0) (m : ℕ) (θ : State g → ℝ),
      Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂generationMeasure G t ω m) P ∧
      (∫ x, θ x ∂intensity P G t (m : ℤ)) =
        ∫ ω, (∫ x, θ x ∂generationMeasure G t ω m) ∂P) ∧
    (∀ t, intensity P G t (-1) = 0) ∧
    (∀ m : ℕ, intensity P G 0 (m : ℤ) = if m = 0 then μ₀ else 0) ∧
    (∀ (t : ℝ≥0) (m : ℕ) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => generationRHS P G Ψ b d τ m θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂intensity P G t (m : ℤ)) =
        (∫ x, θ x ∂intensity P G 0 (m : ℤ)) +
          ∫ s in (0 : ℝ)..(t : ℝ), generationRHS P G Ψ b d τ m θ (Real.toNNReal s)) ∧
    (∀ t, totalIntensity P G t = Measure.sum (fun m : ℕ => intensity P G t (m : ℤ))) ∧
    (∀ t, IsFiniteMeasure (totalIntensity P G t)) ∧
    (∀ t (θ : State g → ℝ), Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂populationMeasure G t ω) P ∧
      (∫ x, θ x ∂totalIntensity P G t) =
        ∫ ω, (∫ x, θ x ∂populationMeasure G t ω) ∂P) ∧
    (totalIntensity P G 0 = μ₀) ∧
    (∀ (t : ℝ≥0) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => totalRHS P G Ψ b d τ θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂totalIntensity P G t) = (∫ x, θ x ∂μ₀) +
        ∫ s in (0 : ℝ)..(t : ℝ), totalRHS P G Ψ b d τ θ (Real.toNNReal s))

end WantedExt.Biology.GenerationStructuredBranchingSDEWanted
