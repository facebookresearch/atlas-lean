/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology

namespace WantedExt.Biology.RidgeScreeningInteractionWanted

/-- Joint screening design: treatment first, followed by all biomarkers. -/
def screeningDesign {Ω : Type*} {m : ℕ} (T : Ω → ℝ) (X : Ω → Fin m → ℝ)
    (ω : Ω) : Fin (m + 1) → ℝ :=
  Fin.cons (T ω) (X ω)

/-- Individual testing design: biomarker, treatment, and their interaction. -/
def interactionDesign {Ω : Type*} {m : ℕ} (T : Ω → ℝ) (X : Ω → Fin m → ℝ)
    (j : Fin m) (ω : Ω) : Fin 3 → ℝ :=
  ![X ω j, T ω, X ω j * T ω]

/-- Population second-moment matrix of a regression design. -/
noncomputable def designMoment {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) (D : Ω → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun k l => ∫ ω, D ω k * D ω l ∂μ

/-- Normal-equation estimate for the criterion
`(1/2) ∑ i, (y i - (D *ᵥ θ) i)^2 + lam ∑ k, (θ k)^2`.
Every coordinate is penalized. At `lam = 0` this is least squares on nonsingular designs;
the matrix inverse gives zero on singular normal equations. -/
noncomputable def penalizedEstimate {n p : ℕ} (D : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) : Fin p → ℝ :=
  (D.transpose * D + (2 * lam) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *ᵥ
    (D.transpose *ᵥ y)

/-- The full regression estimation error scaled by the square root of sample size. -/
noncomputable def scaledError {Ω : Type*} {p : ℕ} (D : Ω → Fin p → ℝ)
    (Y : Ω → ℝ) (θ : Fin p → ℝ) (lam : ℕ → ℝ) (n : ℕ) (sample : Fin n → Ω) :
    Fin p → ℝ :=
  Real.sqrt n • (penalizedEstimate (fun i => D (sample i)) (Y ∘ sample) (lam n) - θ)

/-- **Ridge screening and individual interaction testing in linear regression.**
The full screening error has Gaussian limit with mean `-2lam₀ Sigma⁻¹δ` and covariance
`σ² Sigma⁻¹`, where `Sigma = E[ZZᵀ]`, `Z = (T, X₁, …, Xₘ)`, and `σ²` is the constant
conditional residual variance. The loss is half the sum of squared errors, and the
ridge penalty includes treatment. The rate `lam n / √n → lam₀` admits `lam₀ = 0`.

With treatment independent of the whole biomarker vector, either treatment or the
selected biomarker centered, and a correctly specified homoscedastic individual
model with zero interaction coefficient, the screening vector and interaction
error converge jointly to a Gaussian law. Its selected screening coordinate and
interaction coordinate have zero covariance and are independent. The sequence
`lam = fun _ => 0`, with `lam₀ = 0`, gives the unpenalized theorem.

Finite second moments, measurable observations, and nonsingular population designs
make the linear-regression regularity conditions explicit. Independent subjects are
represented by the sample laws `Measure.pi (fun _ : Fin n => μ)`. Conditional means
and second moments are conditioned on the entire corresponding design. Covariance
here is that of the limiting Gaussian law (the asymptotic sandwich covariance).

Source: J. Wang, A. Patel, J. M. S. Wason and P. J. Newcombe,
"Two-stage penalized regression screening to detect biomarker–treatment interactions
in randomized clinical trials", Biometrics 78 (2022), 141–150,
https://doi.org/10.1111/biom.13424. Numbering follows arXiv:2004.12028v2,
Section 2.4, Theorem 1, Lemma 1 and Corollary 1,
https://arxiv.org/abs/2004.12028v2. -/
public theorem_wanted tendstoInDistribution_ridgeScreening_interaction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (T Y : Ω → ℝ) (X : Ω → Fin m → ℝ)
    (δ : Fin (m + 1) → ℝ) (σ lam₀ : ℝ) (lam : ℕ → ℝ)
    (hT : Measurable T) (hX : Measurable X) (hY : Measurable Y)
    (hT₂ : MemLp T 2 μ) (hX₂ : ∀ j, MemLp (fun ω => X ω j) 2 μ)
    (hY₂ : MemLp Y 2 μ) (hσ : 0 < σ) (hlam : ∀ n, 0 ≤ lam n)
    (hlam₀ : 0 ≤ lam₀) (hlamrate : Tendsto (fun n => lam n / Real.sqrt n) atTop (𝓝 lam₀))
    (hmean : μ[fun ω => Y ω - screeningDesign T X ω ⬝ᵥ δ |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] 0)
    (hvariance : μ[fun ω => (Y ω - screeningDesign T X ω ⬝ᵥ δ) ^ 2 |
      MeasurableSpace.comap (screeningDesign T X) inferInstance] =ᵐ[μ] fun _ => σ ^ 2)
    (hSigma : (designMoment μ (screeningDesign T X)).det ≠ 0) :
    let Z := screeningDesign T X
    let Sigma := designMoment μ Z
    ∃ (γ : Measure (Fin (m + 1) → ℝ)) (hγ : IsGaussian γ),
      letI := hγ
      (∀ k, (∫ z, z k ∂γ) = -2 * lam₀ * (Sigma⁻¹ *ᵥ δ) k) ∧
      (∀ k l, cov[fun z => z k, fun z => z l; γ] = σ ^ 2 * Sigma⁻¹ k l) ∧
      TendstoInDistribution (scaledError Z Y δ lam) atTop id
        (fun n => Measure.pi (fun _ : Fin n => μ)) γ ∧
      (∀ (j : Fin m) (β : Fin 3 → ℝ) (τ : ℝ),
        0 < τ → IndepFun T X μ →
        ((∫ ω, T ω ∂μ) = 0 ∨ (∫ ω, X ω j ∂μ) = 0) → β 2 = 0 →
        let V := interactionDesign T X j
        let G := designMoment μ V
        μ[fun ω => Y ω - V ω ⬝ᵥ β | MeasurableSpace.comap V inferInstance] =ᵐ[μ] 0 →
        μ[fun ω => (Y ω - V ω ⬝ᵥ β) ^ 2 |
          MeasurableSpace.comap V inferInstance] =ᵐ[μ] (fun _ => τ ^ 2) →
        G.det ≠ 0 →
        ∃ (Γ : Measure ((Fin (m + 1) → ℝ) × ℝ)) (hΓ : IsGaussian Γ),
          letI := hΓ
          Γ.map Prod.fst = γ ∧
          (∫ z, z.2 ∂Γ) = 0 ∧
          cov[Prod.snd, Prod.snd; Γ] = τ ^ 2 * G⁻¹ 2 2 ∧
          cov[fun z => z.1 j.succ, Prod.snd; Γ] = 0 ∧
          IndepFun (fun z => z.1 j.succ) Prod.snd Γ ∧
          TendstoInDistribution
            (fun (n : ℕ) (sample : Fin n → Ω) =>
              (scaledError Z Y δ lam n sample,
                scaledError V Y β (fun _ => 0) n sample 2))
            atTop id (fun n => Measure.pi (fun _ : Fin n => μ)) Γ)

end WantedExt.Biology.RidgeScreeningInteractionWanted
