/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Domains.Biology.StatisticalGenetics.MixedModel

/-!
# Cross-population BLUP with genetic correlation

Two population samples share SNP coordinates with correlated Gaussian effects and independent
Gaussian residuals. The conditional law and mean have primal and observation-space formulas.

## References

M. Cai, J. Xiao, S. Zhang et al., "A unified framework for cross-population trait
prediction by leveraging the genetic correlation of polygenic traits", American Journal
of Human Genetics 108 (2021), equations 1–2 and Appendix A, equations A2–A3,
https://doi.org/10.1016/j.ajhg.2021.03.002.
-/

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

private lemma residual_eq_diagonal (n₁ n₂ : ℕ) (σε σξ : ℝ) :
    residualCovariance n₁ n₂ σε σξ =
      diagonal (Sum.elim (fun _ : Fin n₁ => σε ^ 2) (fun _ : Fin n₂ => σξ ^ 2)) := by
  ext i j
  cases i <;> cases j <;> simp [residualCovariance, diagonal, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply]

private lemma kron_noise_eq_diagonal (p : ℕ) (σε σξ : ℝ) :
    kronecker (!![σε ^ 2, 0; 0, σξ ^ 2] : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin p) (Fin p) ℝ) =
      diagonal (fun a : Fin 2 × Fin p => if a.1 = 0 then σε ^ 2 else σξ ^ 2) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [diagonal, Matrix.one_apply, Matrix.of_apply]

private lemma noise_design (n₁ n₂ p : ℕ) (σε σξ : ℝ)
    (X₁ : Matrix (Fin n₁) (Fin p) ℝ) (X₂ : Matrix (Fin n₂) (Fin p) ℝ) :
    kronecker (!![σε ^ 2, 0; 0, σξ ^ 2] : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin p) (Fin p) ℝ) * (genotypeDesign X₁ X₂)ᵀ =
      (genotypeDesign X₁ X₂)ᵀ * residualCovariance n₁ n₂ σε σξ := by
  rw [kron_noise_eq_diagonal, residual_eq_diagonal]
  ext ⟨a, j⟩ i
  cases i <;> fin_cases a <;>
    simp [diagonal_mul, mul_diagonal, genotypeDesign, Matrix.transpose, Matrix.of_apply, mul_comm]

private lemma residual_inv (n₁ n₂ : ℕ) (σε σξ : ℝ)
    (hσε : 0 < σε) (hσξ : 0 < σξ) :
    (residualCovariance n₁ n₂ σε σξ)⁻¹ =
      diagonal (Sum.elim (fun _ : Fin n₁ => (σε ^ 2)⁻¹)
        (fun _ : Fin n₂ => (σξ ^ 2)⁻¹)) := by
  rw [residual_eq_diagonal, Matrix.inv_diagonal]
  congr 1
  have hU : ∀ i : Fin n₁ ⊕ Fin n₂, IsUnit
      ((Sum.elim (fun _ : Fin n₁ => σε ^ 2) (fun _ : Fin n₂ => σξ ^ 2)) i) := by
    intro i
    cases i
    · simp only [Sum.elim_inl]
      exact isUnit_iff_ne_zero.mpr (pow_pos hσε 2).ne'
    · simp only [Sum.elim_inr]
      exact isUnit_iff_ne_zero.mpr (pow_pos hσξ 2).ne'
  have hUv : IsUnit (Sum.elim (fun _ : Fin n₁ => σε ^ 2)
      (fun _ : Fin n₂ => σξ ^ 2)) := Pi.isUnit_iff.mpr hU
  rw [Ring.inverse_of_isUnit hUv]
  ext i
  cases i <;> simp [IsUnit.val_inv_apply, Units.val_inv_eq_inv_val]

private lemma weighted_design (n₁ n₂ p : ℕ) (σε σξ : ℝ)
    (hσε : 0 < σε) (hσξ : 0 < σξ)
    (X₁ : Matrix (Fin n₁) (Fin p) ℝ) (X₂ : Matrix (Fin n₂) (Fin p) ℝ) :
    (genotypeDesign X₁ X₂)ᵀ * (residualCovariance n₁ n₂ σε σξ)⁻¹ *
      genotypeDesign X₁ X₂ =
      populationBlocks ((1 / σε ^ 2) • (X₁ᵀ * X₁))
        ((1 / σξ ^ 2) • (X₂ᵀ * X₂)) := by
  rw [residual_inv n₁ n₂ σε σξ hσε hσξ]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [diagonal, Matrix.of_apply, genotypeDesign, Matrix.transpose, populationBlocks,
      Fintype.sum_sum_type, Matrix.smul_apply, mul_assoc, mul_comm]
  all_goals simp [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc, mul_comm]

private lemma gram_design (n₁ n₂ p : ℕ)
    (X₁ : Matrix (Fin n₁) (Fin p) ℝ) (X₂ : Matrix (Fin n₂) (Fin p) ℝ) :
    (genotypeDesign X₁ X₂)ᵀ * genotypeDesign X₁ X₂ =
      populationBlocks (X₁ᵀ * X₁) (X₂ᵀ * X₂) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [genotypeDesign, Matrix.transpose, Matrix.of_apply,
      populationBlocks, Fintype.sum_sum_type]
  all_goals simp [Matrix.mul_apply, Matrix.of_apply]

private lemma first_row (p : ℕ) (A B : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 × Fin p → ℝ) (j : Fin p) :
    ((populationBlocks A B + kronecker C (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ u) (0, j) =
      (A *ᵥ (fun k => u (0, k))) j + C 0 0 * u (0, j) + C 0 1 * u (1, j) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    populationBlocks, add_mul, Matrix.one_apply,
    Finset.sum_add_distrib, mul_ite, ite_mul, add_assoc]

private lemma first_design (n₁ n₂ p : ℕ)
    (X₁ : Matrix (Fin n₁) (Fin p) ℝ) (X₂ : Matrix (Fin n₂) (Fin p) ℝ)
    (v : Fin n₁ ⊕ Fin n₂ → ℝ) (j : Fin p) :
    ((genotypeDesign X₁ X₂)ᵀ *ᵥ v) (0, j) =
      (X₁ᵀ *ᵥ (fun i => v (Sum.inl i))) j := by
  simp [mulVec, dotProduct, genotypeDesign, Matrix.transpose,
    Matrix.of_apply, Fintype.sum_sum_type]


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
cross-population coefficient in the target normal equation. No symmetry of `Δ` is assumed.

Source: M. Cai, J. Xiao, S. Zhang et al., "A unified framework for cross-population trait
prediction by leveraging the genetic correlation of polygenic traits", American Journal
of Human Genetics 108 (2021), equations 1–2 and Appendix A, equations A2–A3,
https://doi.org/10.1016/j.ajhg.2021.03.002. -/
public theorem condDistrib_crossPopulation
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
    := by
  classical
  let : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp hn₁
  let : Nonempty (Fin n₂) := Fin.pos_iff_nonempty.mp hn₂
  let : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  dsimp only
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
    ((1 / σξ ^ 2) • (X₂ᵀ * X₂)) + kronecker Sigma⁻¹ (1 : Matrix (Fin p) (Fin p) ℝ)
  let A := Xᵀ * X + kronecker Δ (1 : Matrix (Fin p) (Fin p) ℝ)
  let K := kronecker Δ⁻¹ (1 : Matrix (Fin p) (Fin p) ℝ)
  let B := 1 + X * K * Xᵀ
  let μ := fun y => toEuclideanLin (A⁻¹ * Xᵀ) (y - b)
  change G.PosDef ∧ R.PosDef ∧ Λ.PosDef ∧ IsUnit A ∧ IsUnit B ∧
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
  let S := kronecker D (1 : Matrix (Fin p) (Fin p) ℝ)
  let V := phenCov X G R
  have hG : G.PosDef := hSigma.kronecker PosDef.one
  have hR : R.PosDef := by
    dsimp only [R]
    rw [residual_eq_diagonal]
    apply PosDef.diagonal
    intro i
    cases i <;> simpa using pow_pos (by assumption) 2
  have hS : S.PosDef := by
    dsimp only [S, D]
    rw [kron_noise_eq_diagonal]
    apply PosDef.diagonal
    intro i
    split <;> simpa using pow_pos (by assumption) 2
  have hV : V.PosDef := posDef_phenCov hG hR
  have hGd : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hG.det_pos)
  have hRd : IsUnit R.det := by
    have hR₁ : (σε ^ 2 • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)).PosDef :=
      PosDef.one.smul (pow_pos hσε 2)
    have hR₂ : (σξ ^ 2 • (1 : Matrix (Fin n₂) (Fin n₂) ℝ)).PosDef :=
      PosDef.one.smul (pow_pos hσξ 2)
    have hd₁ : IsUnit (σε ^ 2 • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt hR₁.det_pos)
    have hd₂ : IsUnit (σξ ^ 2 • (1 : Matrix (Fin n₂) (Fin n₂) ℝ)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt hR₂.det_pos)
    dsimp only [R, residualCovariance]
    rw [det_fromBlocks_zero₂₁]
    exact hd₁.mul hd₂
  have hSd := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hVd := (isUnit_iff_isUnit_det V).mp hV.isUnit
  have hGi : G⁻¹ = kronecker Sigma⁻¹ (1 : Matrix (Fin p) (Fin p) ℝ) := by
    simp [G, inv_kronecker]
  have hΛ : Λ = Xᵀ * R⁻¹ * X + G⁻¹ := by
    rw [hGi]
    exact congrArg (· + kronecker Sigma⁻¹ (1 : Matrix (Fin p) (Fin p) ℝ))
      (weighted_design n₁ n₂ p σε σξ hσε hσξ X₁ X₂).symm
  have hΛpos : Λ.PosDef := by
    rw [hΛ]
    exact hG.inv.posSemidef_add (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hR.inv.posSemidef.conjTranspose_mul_mul_same X)
  have hSX : S * Xᵀ = Xᵀ * R := noise_design n₁ n₂ p σε σξ X₁ X₂
  have hSXi : S⁻¹ * Xᵀ = Xᵀ * R⁻¹ := by
    calc
      S⁻¹ * Xᵀ = S⁻¹ * (Xᵀ * R) * R⁻¹ := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv R hRd, Matrix.mul_one]
      _ = S⁻¹ * (S * Xᵀ) * R⁻¹ := by rw [hSX]
      _ = Xᵀ * R⁻¹ := by rw [nonsing_inv_mul_cancel_left S Xᵀ hSd]
  have hΔ : kronecker Δ (1 : Matrix (Fin p) (Fin p) ℝ) = S * G⁻¹ := by
    rw [hGi]
    simpa only [Δ, S, kronecker, Matrix.mul_one] using mul_kronecker_mul D Sigma⁻¹
      (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
  have hA : A = S * Λ := by
    dsimp only [A]
    rw [hΔ, hΛ, Matrix.mul_add, ← Matrix.mul_assoc S (Xᵀ * R⁻¹) X,
      ← Matrix.mul_assoc S Xᵀ R⁻¹, hSX, Matrix.mul_assoc Xᵀ R R⁻¹,
      mul_nonsing_inv R hRd, Matrix.mul_one]
  have hAu : IsUnit A := hA ▸ hS.isUnit.mul hΛpos.isUnit
  have hAd := (isUnit_iff_isUnit_det A).mp hAu
  have hK : K = G * S⁻¹ := by
    have hi : (kronecker Δ (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = K := by
      simp [K, kronecker, inv_kronecker]
    rw [← hi, hΔ, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv G hGd]
  have hKX : K * Xᵀ = G * Xᵀ * R⁻¹ := by
    rw [hK, Matrix.mul_assoc, hSXi, ← Matrix.mul_assoc]
  have hB : B = V * R⁻¹ := by
    dsimp only [B, V, phenCov]
    rw [Matrix.mul_assoc X K Xᵀ, hKX, add_mul, mul_nonsing_inv R hRd]
    simp only [Matrix.mul_assoc]
    abel
  have hBu : IsUnit B := hB ▸ hV.isUnit.mul hR.inv.isUnit
  have hBd := (isUnit_iff_isUnit_det B).mp hBu
  have hAG : A * G = Xᵀ * X * G + S := by
    dsimp only [A]
    rw [hΔ, add_mul, Matrix.mul_assoc S G⁻¹,
      nonsing_inv_mul G hGd, Matrix.mul_one]
  have hAGX : A * (G * Xᵀ) = Xᵀ * V := by
    rw [← Matrix.mul_assoc, hAG, Matrix.add_mul, hSX]
    dsimp only [V, phenCov]
    simp only [Matrix.mul_assoc, Matrix.mul_add]
  have hAH : A * (G * Xᵀ * V⁻¹) = Xᵀ := by
    rw [← Matrix.mul_assoc, hAGX, mul_nonsing_inv_cancel_right V Xᵀ hVd]
  have hgain : A⁻¹ * Xᵀ = G * Xᵀ * V⁻¹ := by
    calc
      A⁻¹ * Xᵀ = A⁻¹ * (A * (G * Xᵀ * V⁻¹)) := by rw [hAH]
      _ = G * Xᵀ * V⁻¹ := nonsing_inv_mul_cancel_left A _ hAd
  have hcov : G - G * Xᵀ * V⁻¹ * (X * G) = Λ⁻¹ := by
    symm
    apply inv_eq_right_inv
    have hSA : S⁻¹ * A = Λ := by
      rw [hA, nonsing_inv_mul_cancel_left S Λ hSd]
    rw [← hSA, Matrix.mul_assoc, mul_sub, ← Matrix.mul_assoc A,
      hAH, hAG]
    have hc : Xᵀ * X * G + S - Xᵀ * (X * G) = S := by
      simp only [Matrix.mul_assoc]
      abel
    rw [hc, nonsing_inv_mul S hSd]
  have hmean : ∀ y, μ y = toEuclideanLin (G * Xᵀ * V⁻¹) (y - b) := by
    intro y
    dsimp only [μ]
    rw [hgain]
  have hdual : A⁻¹ * Xᵀ = K * Xᵀ * B⁻¹ := by
    rw [hgain, hKX, hB, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv R hRd]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left R V⁻¹ hRd]
  have hlaw : ∀ᵐ y ∂P.map Y, condDistrib β Y P y = multivariateGaussian (μ y) Λ⁻¹ := by
    have h := condDistrib_mixedModel hβ he hind hG hR hβlaw helaw F X ω
    filter_upwards [h] with y hy
    change condDistrib β Y P y = multivariateGaussian
      (toEuclideanLin (G * Xᵀ * V⁻¹) (y - b))
      (G - G * Xᵀ * V⁻¹ * (X * G)) at hy
    rwa [← hmean y, hcov] at hy
  have hexp : P[β | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun a => μ (Y a) := by
    have h := condExp_mixedModel hβ he hind hG hR hβlaw helaw F X ω
    filter_upwards [h] with a ha
    rw [ha, hmean]
    congr 1
    dsimp only [Y]
    abel
  refine ⟨hG, hR, hΛpos, hAu, hBu, hlaw, hexp, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    dsimp only [μ]
    rw [hdual]
  · intro y
    refine ⟨toEuclideanLin B⁻¹ (y - b), ?_, ?_⟩
    · change toLpLin 2 2 B (toLpLin 2 2 B⁻¹ (y - b)) = y - b
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
        mul_nonsing_inv B hBd, toLpLin_one, LinearMap.id_apply]
    · dsimp only [μ]
      rw [hdual]
      change toLpLin 2 2 (K * Xᵀ * B⁻¹) (y - b) = _
      rw [toLpLin_mul_same, LinearMap.comp_apply]
  · have hβint : Integrable β P := by
      have hi : Integrable id (P.map β) := by
        rw [hβlaw]
        exact IsGaussian.integrable_id
      exact (integrable_map_measure aestronglyMeasurable_id hβ.aemeasurable).mp hi
    let T := (toEuclideanLin (targetDesign Xnew)).toContinuousLinearMap
    have ht := ContinuousLinearMap.comp_condExp_comm
      (m := MeasurableSpace.comap Y inferInstance) hβint T
    filter_upwards [ht, hexp] with a ha hb
    exact ha.symm.trans (congrArg T hb)
  · intro hρ
    have hd : Sigma.det ≠ 0 := by
      exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit)
    have hi : Sigma⁻¹ = Sigma.det⁻¹ •
        (!![σ₂ ^ 2, -(ρ * σ₁ * σ₂); -(ρ * σ₁ * σ₂), σ₁ ^ 2] :
          Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
      rfl
    dsimp only [Δ, D]
    rw [hi]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      hd, hρ, ne_of_gt hσ₁, ne_of_gt hσ₂, ne_of_gt hσε, ne_of_gt hσξ]
  · intro y j
    have hn : toEuclideanLin A (μ y) = toEuclideanLin Xᵀ (y - b) := by
      dsimp only [μ]
      change toLpLin 2 2 A (toLpLin 2 2 (A⁻¹ * Xᵀ) (y - b)) = _
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
        mul_nonsing_inv_cancel_left A Xᵀ hAd]
    have hj := congrArg (fun v => v.ofLp (0, j)) hn
    change (A *ᵥ (μ y).ofLp) (0, j) = (Xᵀ *ᵥ (y - b).ofLp) (0, j) at hj
    dsimp only [A, X] at hj
    rw [gram_design, first_row, first_design] at hj
    exact hj


end WantedExt.Biology.CrossPopulationBLUPWanted
