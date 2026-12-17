/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.CrossPopulationBLUP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Correlated and uncorrelated cross-population prediction

The tests use nonzero genotype designs, unequal residual variances, and known nonzero covariate
means. Correlation gives a nonzero auxiliary coefficient; without correlation the target normal
equation reduces to scalar shrinkage. Two-SNP instances with two target samples check the SNP-`1`
equation in both cases.
-/

namespace DomainsTest.Biology.CrossPopulationBLUP

open Matrix MeasureTheory ProbabilityTheory WithLp
open WantedExt.Biology.CrossPopulationBLUPWanted

private lemma correlated_covariance : (effectCovariance 1 1 (1 / 2)).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [effectCovariance, Matrix.conjTranspose_apply]
  · intro x hx
    have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      apply hx
      funext i
      fin_cases i <;> simp_all
    norm_num [dotProduct, mulVec, Fin.sum_univ_two, effectCovariance,
      Matrix.of_apply, star_trivial, Pi.star_apply]
    rcases hn with hn | hn
    · have hq := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have hq := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma uncorrelated_covariance : (effectCovariance 1 1 0).PosDef := by
  have h : effectCovariance 1 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [effectCovariance, Matrix.one_apply]
  rw [h]
  exact PosDef.one

/-- With correlation `1 / 2`, the auxiliary coefficient is nonzero in the target equation. -/
public theorem correlated_prediction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Ω → EuclideanSpace ℝ (Fin 2 × Fin 1))
    (e : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hβ : Measurable β) (he : Measurable e) (hind : IndepFun β e P)
    (hβlaw : P.map β = multivariateGaussian 0
      (kronecker (effectCovariance 1 1 (1 / 2)) (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    (helaw : P.map e = multivariateGaussian 0 (residualCovariance 1 1 1 2)) :
    let Δ := (!![1 ^ 2, 0; 0, 2 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      (effectCovariance 1 1 (1 / 2))⁻¹
    let X := genotypeDesign (!![1] : Matrix (Fin 1) (Fin 1) ℝ) !![2]
    let A := Xᵀ * X + kronecker Δ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let μ := fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) =>
      toEuclideanLin (A⁻¹ * Xᵀ) (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2)))
    Δ 0 1 ≠ 0 ∧ Δ 1 0 ≠ 0 ∧
      ∀ y, (1 + Δ 0 0) * (μ y).ofLp (0, 0) + Δ 0 1 * (μ y).ofLp (1, 0) =
        (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2))).ofLp (Sum.inl 0) := by
  dsimp only
  let h := condDistrib_crossPopulation 1 1 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) !![1] !![2] !![1] !![1] (toLp 2 (fun _ => 1))
    (toLp 2 (fun _ => 2)) !![3] 1 1 (1 / 2) 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) correlated_covariance P β e hβ he hind hβlaw helaw
  have hc := h.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)
  refine ⟨hc.1, hc.2, ?_⟩
  intro y
  have hn := h.2.2.2.2.2.2.2.2.2.2.2 y 0
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLin'_apply,
    Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose,
    Matrix.of_apply, Matrix.fromBlocks, add_mul] using hn

/-- Without genetic correlation, the cross-population coefficient is zero, so the
first-population normal equation reduces to scalar shrinkage `(X₁ᵀ X₁ + Δ 0 0) μ₁ = X₁ᵀ (y - b)`,
here `2 μ₁ = y - b`. -/
public theorem uncorrelated_shrinkage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Ω → EuclideanSpace ℝ (Fin 2 × Fin 1))
    (e : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hβ : Measurable β) (he : Measurable e) (hind : IndepFun β e P)
    (hβlaw : P.map β = multivariateGaussian 0
      (kronecker (effectCovariance 1 1 0) (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    (helaw : P.map e = multivariateGaussian 0 (residualCovariance 1 1 1 2)) :
    let Δ := (!![1 ^ 2, 0; 0, 2 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      (effectCovariance 1 1 0)⁻¹
    let X := genotypeDesign (!![1] : Matrix (Fin 1) (Fin 1) ℝ) !![2]
    let A := Xᵀ * X + kronecker Δ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let μ := fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) =>
      toEuclideanLin (A⁻¹ * Xᵀ) (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2)))
    ∀ y, 2 * (μ y).ofLp (0, 0) =
      (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2))).ofLp (Sum.inl 0) := by
  dsimp only
  let h := condDistrib_crossPopulation 1 1 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) !![1] !![2] !![1] !![1] (toLp 2 (fun _ => 1))
    (toLp 2 (fun _ => 2)) !![3] 1 1 0 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) uncorrelated_covariance P β e hβ he hind hβlaw helaw
  intro y
  have hn := h.2.2.2.2.2.2.2.2.2.2.2 y 0
  have hSigmaTest : effectCovariance 1 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [effectCovariance, Matrix.one_apply]
  simpa [hSigmaTest, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLin'_apply,
    Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose,
    Matrix.of_apply, Matrix.fromBlocks, Matrix.one_apply, two_mul] using hn

/-- With correlation `1 / 2` on two SNPs and two target samples, the SNP-`1` target equation keeps
a nonzero auxiliary coefficient and a cross-SNP term from the off-diagonal entry of `X₁ᵀ * X₁`. -/
public theorem correlated_prediction_two_snps {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (e : Ω → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))
    (hβ : Measurable β) (he : Measurable e) (hind : IndepFun β e P)
    (hβlaw : P.map β = multivariateGaussian 0
      (kronecker (effectCovariance 1 1 (1 / 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (helaw : P.map e = multivariateGaussian 0 (residualCovariance 2 1 1 2)) :
    let Δ := (!![1 ^ 2, 0; 0, 2 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      (effectCovariance 1 1 (1 / 2))⁻¹
    let X := genotypeDesign (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![1, 2] : Matrix (Fin 1) (Fin 2) ℝ)
    let A := Xᵀ * X + kronecker Δ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let μ := fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
      toEuclideanLin (A⁻¹ * Xᵀ) (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2)))
    Δ 0 1 ≠ 0 ∧ Δ 1 0 ≠ 0 ∧
      ∀ y, (μ y).ofLp (0, 0) + 2 * (μ y).ofLp (0, 1) + Δ 0 0 * (μ y).ofLp (0, 1) +
          Δ 0 1 * (μ y).ofLp (1, 1) =
        (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2))).ofLp (Sum.inl 0) +
          (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2))).ofLp (Sum.inl 1) := by
  dsimp only
  let h := condDistrib_crossPopulation 2 1 2 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) !![1, 1; 0, 1] !![1, 2] !![1; 1] !![1] (toLp 2 (fun _ => 1))
    (toLp 2 (fun _ => 2)) !![3, 4] 1 1 (1 / 2) 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) correlated_covariance P β e hβ he hind hβlaw helaw
  have hc := h.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)
  refine ⟨hc.1, hc.2, ?_⟩
  intro y
  have hn := h.2.2.2.2.2.2.2.2.2.2.2 y 1
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLin'_apply,
    Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.transpose, Matrix.of_apply, Matrix.fromBlocks,
    one_add_one_eq_two] using hn

/-- Without genetic correlation on two SNPs and two target samples, the SNP-`1` target equation has
no auxiliary term: row `1` of `X₁ᵀ * X₁` is `(1, 2)` and `Δ 0 0 = 1`. -/
public theorem uncorrelated_shrinkage_two_snps {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
    (e : Ω → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1))
    (hβ : Measurable β) (he : Measurable e) (hind : IndepFun β e P)
    (hβlaw : P.map β = multivariateGaussian 0
      (kronecker (effectCovariance 1 1 0) (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (helaw : P.map e = multivariateGaussian 0 (residualCovariance 2 1 1 2)) :
    let Δ := (!![1 ^ 2, 0; 0, 2 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      (effectCovariance 1 1 0)⁻¹
    let X := genotypeDesign (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![1, 2] : Matrix (Fin 1) (Fin 2) ℝ)
    let A := Xᵀ * X + kronecker Δ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let μ := fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
      toEuclideanLin (A⁻¹ * Xᵀ) (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2)))
    ∀ y, (μ y).ofLp (0, 0) + 2 * (μ y).ofLp (0, 1) + (μ y).ofLp (0, 1) =
      (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2))).ofLp (Sum.inl 0) +
        (y - toLp 2 (Sum.elim (fun _ => 1) (fun _ => 2))).ofLp (Sum.inl 1) := by
  dsimp only
  let h := condDistrib_crossPopulation 2 1 2 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) !![1, 1; 0, 1] !![1, 2] !![1; 1] !![1] (toLp 2 (fun _ => 1))
    (toLp 2 (fun _ => 2)) !![3, 4] 1 1 0 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) uncorrelated_covariance P β e hβ he hind hβlaw helaw
  intro y
  have hn := h.2.2.2.2.2.2.2.2.2.2.2 y 1
  have hSigmaTest : effectCovariance 1 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [effectCovariance, Matrix.one_apply]
  simpa [hSigmaTest, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLin'_apply,
    Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.transpose, Matrix.of_apply, Matrix.fromBlocks, Matrix.one_apply,
    one_add_one_eq_two] using hn

end DomainsTest.Biology.CrossPopulationBLUP
