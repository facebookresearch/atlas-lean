/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace WantedExt.Biology.CrossPopulationBLUPWanted

open Matrix MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Biology.StatisticalGenetics.MixedModel

/-- Covariance of the two effects at one SNP, with genetic correlation `ρ`. -/
def effectCovariance (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ₁ ^ 2, ρ * σ₁ * σ₂; ρ * σ₁ * σ₂, σ₂ ^ 2]

/-- Population-major block diagonal genotype design on the same SNP coordinates. -/
def genotypeDesign {n₁ n₂ p : ℕ} (X₁ : Matrix (Fin n₁) (Fin p) ℝ)
    (X₂ : Matrix (Fin n₂) (Fin p) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin 2 × Fin p) ℝ :=
  Sum.elim (fun i a => if a.1 = 0 then X₁ i a.2 else 0)
    (fun i a => if a.1 = 1 then X₂ i a.2 else 0)

/-- Two diagonal SNP blocks in population-major product coordinates. -/
def populationBlocks {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) ℝ :=
  fun a b => if a.1 = b.1 then
    if a.1 = 0 then A a.2 b.2 else B a.2 b.2
  else 0

/-- Independent residual covariance blocks for the two samples. -/
def residualCovariance (n₁ n₂ : ℕ) (σε σξ : ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ :=
  fromBlocks (σε ^ 2 • 1) 0 0 (σξ ^ 2 • 1)

/-- New target-population genotypes applied to the first population's effects. -/
def targetDesign {n p : ℕ} (Xnew : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin 2 × Fin p) ℝ :=
  fun i a => if a.1 = 0 then Xnew i a.2 else 0

/-- **Cross-population BLUP with genetic correlation.** For fixed covariate effects and
variance parameters, the posterior effects are Gaussian with precision `Λ` and mean `μ`.
The primal and observation-space formulas agree, and predicting new target genetic values
amounts to applying `Xnew` to the first population block of `μ`.

The joint prior `N(0, Sigma ⊗ I)` encodes independent SNP pairs, each with covariance `Sigma`; the
block diagonal residual law encodes independent Gaussian noises. The noises are also independent of
the effects. Both sample sizes and the shared SNP count are positive, all standard deviations are
positive, and the effect covariance `Sigma` is positive definite (so `|ρ| < 1`). These are the
nondegeneracy conditions for the inverse formulas. The genotype matrices `X₁` and `X₂` are arbitrary
real matrices. Conditional laws and expectations are stated almost everywhere. The response uses the
population-major ordering `(β₁, β₂)` and covariate design `diag(Z₁, Z₂)`, so its two blocks are
`Z₁ ω₁ + X₁ β₁ + ε` and `Z₂ ω₂ + X₂ β₂ + ξ`.

The conditional-mean identification is the instance of `condExp_mixedModel` with fixed
design `F`, random-effect design `X`, fixed effects `ω`, and covariances `G` and `R`.
The observation-space solve has `n₁ + n₂` coordinates. Nonzero correlation gives a nonzero
cross-population coefficient in the target normal equation; realized sensitivity can
still vanish for particular genotype matrices or responses. No symmetry of `Δ` is assumed.

Source: M. Cai, J. Xiao, S. Zhang et al., "A unified framework for cross-population trait
prediction by leveraging the genetic correlation of polygenic traits", American Journal
of Human Genetics 108 (2021), equations 1–2 and Appendix A, equations A2–A3,
https://doi.org/10.1016/j.ajhg.2021.03.002. -/
public theorem_wanted condDistrib_crossPopulation
    (n₁ n₂ p k₁ k₂ nnew : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hp : 0 < p)
    (X₁ : Matrix (Fin n₁) (Fin p) ℝ) (X₂ : Matrix (Fin n₂) (Fin p) ℝ)
    (Z₁ : Matrix (Fin n₁) (Fin k₁) ℝ) (Z₂ : Matrix (Fin n₂) (Fin k₂) ℝ)
    (ω₁ : EuclideanSpace ℝ (Fin k₁)) (ω₂ : EuclideanSpace ℝ (Fin k₂))
    (Xnew : Matrix (Fin nnew) (Fin p) ℝ)
    (σ₁ σ₂ ρ σε σξ : ℝ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hσε : 0 < σε) (hσξ : 0 < σξ) (hSigma : (effectCovariance σ₁ σ₂ ρ).PosDef)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Ω → EuclideanSpace ℝ (Fin 2 × Fin p))
    (e : Ω → EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂))
    (hβ : Measurable β) (he : Measurable e) (hind : IndepFun β e P)
    (hβlaw : P.map β = multivariateGaussian 0
      (kronecker (effectCovariance σ₁ σ₂ ρ) (1 : Matrix (Fin p) (Fin p) ℝ)))
    (helaw : P.map e = multivariateGaussian 0 (residualCovariance n₁ n₂ σε σξ)) :
    let Sigma := effectCovariance σ₁ σ₂ ρ
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![σε ^ 2, 0; 0, σξ ^ 2]
    let Δ := D * Sigma⁻¹
    let G := kronecker Sigma (1 : Matrix (Fin p) (Fin p) ℝ)
    let R := residualCovariance n₁ n₂ σε σξ
    let X := genotypeDesign X₁ X₂
    let F := fromBlocks Z₁ 0 0 Z₂
    let ω : EuclideanSpace ℝ (Fin k₁ ⊕ Fin k₂) :=
      toLp 2 (Sum.elim ω₁.ofLp ω₂.ofLp)
    let b := toEuclideanLin F ω
    let Y := fun a => b + toEuclideanLin X (β a) + e a
    let Λ := populationBlocks ((1 / σε ^ 2) • (X₁ᵀ * X₁))
      ((1 / σξ ^ 2) • (X₂ᵀ * X₂)) +
      kronecker Sigma⁻¹ (1 : Matrix (Fin p) (Fin p) ℝ)
    let A := Xᵀ * X + kronecker Δ (1 : Matrix (Fin p) (Fin p) ℝ)
    let K := kronecker Δ⁻¹ (1 : Matrix (Fin p) (Fin p) ℝ)
    let B := 1 + X * K * Xᵀ
    let μ := fun y => toEuclideanLin (A⁻¹ * Xᵀ) (y - b)
    G.PosDef ∧ R.PosDef ∧ Λ.PosDef ∧ IsUnit A ∧ IsUnit B ∧
      (∀ᵐ y ∂P.map Y, condDistrib β Y P y = multivariateGaussian (μ y) Λ⁻¹) ∧
      (P[β | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun a => μ (Y a)) ∧
      (∀ y, μ y = toEuclideanLin (K * Xᵀ * B⁻¹) (y - b)) ∧
      (∀ y, ∃ z : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂),
        toEuclideanLin B z = y - b ∧ μ y = toEuclideanLin (K * Xᵀ) z) ∧
      (P[fun a => toEuclideanLin (targetDesign Xnew) (β a) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
        fun a => toEuclideanLin (targetDesign Xnew) (μ (Y a))) ∧
      (ρ ≠ 0 → Δ 0 1 ≠ 0 ∧ Δ 1 0 ≠ 0) ∧
      (∀ (y : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)) (j : Fin p),
        ((X₁ᵀ * X₁) *ᵥ (fun k => (μ y).ofLp (0, k))) j +
          Δ 0 0 * (μ y).ofLp (0, j) + Δ 0 1 * (μ y).ofLp (1, j) =
          (X₁ᵀ *ᵥ (fun i => (y - b).ofLp (Sum.inl i))) j)

end WantedExt.Biology.CrossPopulationBLUPWanted
