/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
public import MathlibExt.Probability.Statistics.PCA

/-!
# Cross moments of principal component scores

The population statement uses the **centered** covariance bilinear form of a Hilbert-space law.
The sample statement uses the column-centered matrix and the ordered sample covariance eigenbasis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix
open scoped InnerProductSpace

namespace MathlibExt.Probability.Statistics.PCA

/-- For a Borel probability law `P` with finite second moment on a real Hilbert space, take an
orthonormal family `φ`. If the centered covariance operator sends `φ i` to `λ • φ i`, the mean
product of the scores of `x - E[x]` along `φ i` and `φ j` is `λ` for `i = j` and zero otherwise.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, §3.2.1;
the Hilbert-space cross-moment identity is derived here. -/
theorem centeredScoreMoment_eq_eigenvalue {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [DecidableEq ι] {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    {φ : ι → E} (hφ : Orthonormal ℝ φ) (i j : ι) {eig : ℝ}
    (hi : continuousLinearMapOfBilin (covarianceBilin P) (φ i) = eig • φ i) :
    (∫ x, ⟪φ i, x - ∫ y, y ∂P⟫_ℝ * ⟪φ j, x - ∫ y, y ∂P⟫_ℝ ∂P) =
      if i = j then eig else 0 := by
  calc
    _ = covarianceBilin P (φ i) (φ j) := (covarianceBilin_apply hP (φ i) (φ j)).symm
    _ = _ := by
      rw [← continuousLinearMapOfBilin_apply (covarianceBilin P), hi, real_inner_smul_left,
        orthonormal_iff_ite.mp hφ]
      by_cases hij : i = j <;> simp [hij]

/-- For any real data matrix `X` with `n` observation rows and `p` columns, and any two directions
`v,w`, the sum of the products of their column-centered scores divided by `n - 1` is `vᵀ S w`,
where `S` is the sample covariance matrix. For `n ≤ 1` both sides are zero (division is total).

Sources: derived here by bilinearity from the sample covariance and score formulas of
I. T. Jolliffe, *Principal Component Analysis*, 2nd ed., §3.1, equations (3.1.1)–(3.1.2). -/
theorem sampleCrossMoment_scores {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v w : Fin p → ℝ) :
    ((n : ℝ) - 1)⁻¹ * (scores X v ⬝ᵥ scores X w) = v ⬝ᵥ sampleCov X *ᵥ w := by
  simp only [sampleCov, scores, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm (center X *ᵥ w)]

/-- For a real `n × p` matrix, the sample cross moment (divisor `n - 1`) of the centered scores
on its `i`-th and `j`-th ordered sample covariance eigenvectors is zero for distinct indices and
the `j`-th eigenvalue otherwise. Ties are allowed. For `n ≤ 1` the covariance is the zero matrix.

Sources: derived here from I. T. Jolliffe, *Principal Component Analysis*, 2nd ed., §3.1,
equations (3.1.1)–(3.1.2); this is the finite-grid counterpart of Tian, Patel and Burgess,
https://doi.org/10.1002/sim.10222, §3.2.1. -/
theorem sampleCrossMoment_eigenScores {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i j : Fin p) :
    let hS := sampleCov_isHermitian X
    let v := orderedEigenbasis hS
    ((n : ℝ) - 1)⁻¹ * (scores X (v i) ⬝ᵥ scores X (v j)) =
      if i = j then orderedEigenvalues hS j else 0 := by
  dsimp only
  rw [sampleCrossMoment_scores, mulVec_orderedEigenbasis, dotProduct_smul, smul_eq_mul]
  have h := orthonormal_iff_ite.mp (orderedEigenbasis (sampleCov_isHermitian X)).orthonormal j i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [h]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

end MathlibExt.Probability.Statistics.PCA
