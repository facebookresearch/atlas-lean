/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.GenerationStructuredBranchingSDEWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

namespace WantedExt.Biology.GenerationReweightingWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.GenerationStructuredBranchingSDEWanted
open scoped ENNReal NNReal

/-- Pathwise reweighted empirical measure at time `t`: each living cell `a` contributes its current
position with weight `2 ^ (-a.length)`, i.e. each observed cell is weighted by `2 ^ (-m)` for its
number `m` of recorded divisions. -/
noncomputable def reweightedEmpirical {g : ℕ} {Ω : Type*} (G : Genealogy g Ω)
    (t : ℝ≥0) (ω : Ω) : Measure (State g) := by
  classical
  exact Measure.sum (fun a : Cell =>
    if Alive G t ω a then ((2 : ℝ≥0∞)⁻¹ ^ a.length) • Measure.dirac (position G t ω a)
    else 0)

/-- Reweighted distribution `ρ̄ t = ∑ m ≥ 0, 2 ^ (-m) • ρ t m`, where `ρ = intensity P G t`. -/
noncomputable def reweightedIntensity {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Genealogy g Ω) (t : ℝ≥0) : Measure (State g) :=
  Measure.sum (fun m : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ m) • intensity P G t (m : ℤ))

/-- Weak right-hand side of the reweighted equation at time `t` for a test `θ`:
`∫ (L θ - (d t) θ) dρ̄`, where `L = diffusionOperator Ψ τ t` and `ρ̄ = reweightedIntensity P G t`.
The division rate `b` is absent: proliferation has been reweighted away. -/
noncomputable def reweightedRHS {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (Ψ d : ℝ≥0 → State g → ℝ) (τ : ℝ)
    (θ : State g → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ x, diffusionOperator Ψ τ t θ x - d t x * θ x ∂reweightedIntensity P G t

/-- Law `p t` of the underlying non-branching SDE `dX = -∇Ψ dt + √τ dB`, realized by the founder
cell's diffusion path, which solves the gradient SDE for all times under `IsBranchingSDE`. -/
noncomputable def founderDiffusionLaw {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Genealogy g Ω) (t : ℝ≥0) : Measure (State g) :=
  P.map (fun ω => G.path [] ω t)

/-- **Generation reweighting removes proliferation, Corollary 6.** Under the hypotheses of the
generation-structured master equation — probability founder law `μ₀`, `τ ≥ 0`, differentiable
potential with measurable Lipschitz gradient, measurable nonnegative rates with `b + d` bounded
above, and an independently driven binary branching gradient SDE realization — the reweighted
distribution `ρ̄ = ∑ m ≥ 0, 2 ^ (-m) ρ(m)` is finite, starts from `μ₀`, and solves
`∂ ρ̄ = L* ρ̄ - d ρ̄` weakly in time-integrated form for compactly supported `C²` tests; pairings
hold for every bounded measurable test through the pathwise reweighted empirical measure. If the
death rate vanishes, then `ρ̄ t` equals the law `p t` of the underlying non-branching SDE for all
`t`, whatever the division rate `b`: weighting each observed cell by `2 ^ (-m)` deconvolves
proliferation exactly. The founder law is already a probability measure, as in the master equation.

E. Ventre, A. Forrow, N. Gadhiwala, P. Chakraborty, O. Angel and G. Schiebinger,
"Trajectory inference for a branching SDE model of cell differentiation via lineage tracing",
Journal of Mathematical Biology 92(5) (2026), 68, DOI 10.1007/s00285-026-02375-5,
Section 3.2, Corollary 6 and its proof, Section 5 (bias under death and subsampling,
Proposition 9). -/
public theorem_wanted generation_reweighting_removes_proliferation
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
    (∀ t : ℝ≥0, IsFiniteMeasure (reweightedIntensity P G t)) ∧
    (∀ (t : ℝ≥0) (θ : State g → ℝ),
      Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂reweightedEmpirical G t ω) P ∧
      (∫ x, θ x ∂reweightedIntensity P G t) =
        ∫ ω, (∫ x, θ x ∂reweightedEmpirical G t ω) ∂P) ∧
    (reweightedIntensity P G 0 = μ₀) ∧
    (∀ (t : ℝ≥0) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => reweightedRHS P G Ψ d τ θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂reweightedIntensity P G t) =
        (∫ x, θ x ∂reweightedIntensity P G 0) +
          ∫ s in (0 : ℝ)..(t : ℝ), reweightedRHS P G Ψ d τ θ (Real.toNNReal s)) ∧
    ((∀ t x, d t x = 0) →
      ∀ t : ℝ≥0, reweightedIntensity P G t = founderDiffusionLaw P G t)

end WantedExt.Biology.GenerationReweightingWanted
