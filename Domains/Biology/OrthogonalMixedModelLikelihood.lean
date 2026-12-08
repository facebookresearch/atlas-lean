/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BOLTLMM

/-!
# Orthogonal invariance of the linear mixed model likelihood

`transformedModel` changes individual coordinates and preserves variance components.
`logLik_orthogonal` proves the Gram, relationship and covariance identities, heritability
invariance and equality of marginal log-likelihoods under an orthogonal transformation.

Source: R. Mott, C. Fischer, P. Prins et al., "Private genomes and public SNPs: homomorphic
encryption of genotypes and phenotypes for shared quantitative genetics", Genetics (2020),
"Statistical preliminaries" and "Orthogonal transformations", Equations 1–16,
https://doi.org/10.1534/genetics.120.303153.
-/

@[expose] public section

namespace WantedExt.Biology.OrthogonalMixedModelLikelihoodWanted

open Matrix MathlibExt.Biology.StatisticalGenetics.BOLTLMM

/-- For a mixed model with relationship matrix `K` and any real `n × n` matrix `P`, the mixed
model after transforming individual coordinates by `P`, with genetic relationship matrix
`P K Pᵀ` and the original variance components. -/
noncomputable def transformedModel {n : ℕ} (M : Model n)
    (P : Matrix (Fin n) (Fin n) ℝ) : Model n where
  K := P * M.K * Pᵀ
  σg2 := M.σg2
  σe2 := M.σe2
  posSemidef_K := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      M.posSemidef_K.mul_mul_conjTranspose_same P
  σg2_nonneg := M.σg2_nonneg
  σe2_pos := M.σe2_pos

/-- **Orthogonal invariance of the linear mixed model likelihood.** For a phenotype `y`, covariates
`X` and a real genotype matrix `H` (standardized in the source) on `n > 0` individuals and `m > 0`
SNPs, let `K = (1 / m) H Hᵀ` and take positive genetic and environmental variances. For every
orthogonal `P`, the transformed data `z = P y`, `W = P X`, `F = P H` have the same SNP Gram matrix,
relationship matrix `P K Pᵀ` and phenotypic covariance `P V Pᵀ`. The transformed model keeps both
variance components and their heritability ratio, and has the same marginal log-likelihood at every
covariate coefficient, SNP effect and SNP index, with mean `X α + β hⱼ`. The model parameter `M`
ranges over all admissible variance components; `hg` strengthens its nonnegative genetic variance to
the page's strictly positive variance.

Source: R. Mott, C. Fischer, P. Prins et al., "Private genomes and public SNPs: homomorphic
encryption of genotypes and phenotypes for shared quantitative genetics", Genetics (2020),
"Statistical preliminaries" and "Orthogonal transformations", Equations 1–16,
https://doi.org/10.1534/genetics.120.303153. -/
public theorem logLik_orthogonal {n p m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ * P = 1) (M : Model n) (hg : 0 < M.σg2)
    (hK : M.K = (1 / (m : ℝ)) • (H * Hᵀ)) :
    let z := P *ᵥ y
    let W := P * X
    let F := P * H
    let N := transformedModel M P
    (Fᵀ * F = Hᵀ * H) ∧
      ((1 / (m : ℝ)) • (F * Fᵀ) = P * M.K * Pᵀ) ∧
      (N.V = P * M.V * Pᵀ) ∧
      (P * M.V * Pᵀ = M.σg2 • (P * M.K * Pᵀ) + M.σe2 • 1) ∧
      (N.σg2 = M.σg2 ∧ N.σe2 = M.σe2 ∧
        N.σg2 / (N.σg2 + N.σe2) = M.σg2 / (M.σg2 + M.σe2)) ∧
      ∀ (α : Fin p → ℝ) (β : ℝ) (j : Fin m),
        N.logLik z (W *ᵥ α + β • (fun i => F i j)) =
          M.logLik y (X *ᵥ α + β • (fun i => H i j))
    := by
  have _ := hn
  have _ := hm
  have _ := hg
  dsimp only
  have hPP : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hPi : P⁻¹ = Pᵀ := inv_eq_left_inv hP
  have hPt : (Pᵀ)⁻¹ = P := inv_eq_right_inv hP
  have hV : P * M.V * Pᵀ = M.σg2 • (P * M.K * Pᵀ) + M.σe2 • 1 := by
    simp only [Model.V, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc, hPP]
  have hN : (transformedModel M P).V = P * M.V * Pᵀ := by
    rw [hV]
    rfl
  have hdet : (P * M.V * Pᵀ).det = M.V.det := by
    rw [← hPi]
    exact det_conj ((isUnit_iff_isUnit_det P).mpr (isUnit_det_of_left_inverse hP)) M.V
  have hinv : (P * M.V * Pᵀ)⁻¹ = P * M.V⁻¹ * Pᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hPi, hPt, Matrix.mul_assoc]
  have hdot (u v : Fin n → ℝ) : (P *ᵥ u) ⬝ᵥ (P *ᵥ v) = u ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hP,
      Matrix.one_mulVec]
  refine ⟨?_, ?_, hN, hV, ⟨rfl, rfl, rfl⟩, ?_⟩
  · calc
      (P * H)ᵀ * (P * H) = Hᵀ * (Pᵀ * P) * H := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Hᵀ * H := by rw [hP, Matrix.mul_one]
  · rw [hK]
    simp only [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  · intro α β j
    have hcol : (fun i => (P * H) i j) = P *ᵥ (fun i => H i j) := rfl
    have hmean : (P * X) *ᵥ α + β • (fun i => (P * H) i j) =
        P *ᵥ (X *ᵥ α + β • (fun i => H i j)) := by
      rw [hcol, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [hmean, Model.logLik, Model.logLik, ← Matrix.mulVec_sub, hN, hdet, hinv]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec _ Pᵀ P, hP, Matrix.one_mulVec, hdot]

end WantedExt.Biology.OrthogonalMixedModelLikelihoodWanted
