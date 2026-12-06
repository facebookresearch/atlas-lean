/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Batteries.Util.ProofWanted
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic

/-!
# Posterior latent factors in spatial multimodal probabilistic PCA

M. Chen, R. Cheng, J. He, J. Chen and J. Zhang, *SMOPCA: spatially aware dimension reduction
integrating multi-omics improves the efficiency of spatial domain detection*, Genome Biology
(2025), doi:10.1186/s13059-025-03576-9, Methods, equations (1)–(7).

A latent row is a vector over sites, not a vector over modalities. The prior is a product
**over rows**: Gaussian row marginals alone would not specify it. The site covariance is the
Gram matrix of the spatial kernel (the paper uses Matérn 3/2 by default); it must be strictly
positive definite on the sampled sites for the inverse-covariance formula below.
-/

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.SpatialMultimodalPCA

/-- For strictly positive variance `v`, this is the conditional Lebesgue density of the observation
matrix given the latent rows: a product of Gaussian densities centered at the entries of `W Z`
(Lemma 1). At `v = 0`, the conditional law is a point mass at `W Z`, not the scalar-density
model used here. -/
noncomputable def observationDensity {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (v : ℝ≥0) (Y : Matrix (Fin m) (Fin n) ℝ) (z : Fin d → EuclideanSpace ℝ (Fin n)) : ℝ :=
  let Z := Matrix.of fun l i ↦ z l i
  ∏ j, ∏ i, gaussianPDFReal ((W * Z) j i) v (Y j i)

private theorem observationDensity_eq_frobenius {m d n : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (v : ℝ≥0) (Y : Matrix (Fin m) (Fin n) ℝ) (z : Fin d → EuclideanSpace ℝ (Fin n)) :
    let R := Y - W * (Matrix.of fun l i ↦ z l i)
    observationDensity W v Y z = ((Real.sqrt (2 * Real.pi * v))⁻¹) ^ (m * n) *
      Real.exp (-(∑ j, ∑ i, (R j i) ^ 2) / (2 * v)) := by
  dsimp only
  unfold observationDensity gaussianPDFReal
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  rw [← pow_mul, Nat.mul_comm n m]
  congr 2
  simp only [Matrix.sub_apply, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- For fixed observations and strictly positive noise variance in every modality, weight the
product prior on the latent rows by each modality's conditional likelihood raised to its own
power. The prior enters once, and the total mass is the evidence. If a variance is zero, this
construction does not condition on the corresponding noiseless observation. -/
noncomputable def weightedLatentJoint {K d n : ℕ} {m : Fin K → ℕ}
    (cov : Matrix (Fin n) (Fin n) ℝ) (W : ∀ k, Matrix (Fin (m k)) (Fin d) ℝ)
    (v : Fin K → ℝ≥0) (α : Fin K → ℝ) (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) :
    Measure (Fin d → EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 cov).withDensity fun z ↦
    ∏ k, (ENNReal.ofReal (observationDensity (W k) (v k) (Y k) z)) ^ (α k)

/-- The common posterior precision on sites: prior precision plus one weighted observation
precision per modality. -/
noncomputable def posteriorPrecision {K n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin K → ℝ≥0) (α : Fin K → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cov⁻¹ + (∑ k, α k / (v k : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- The information vector for row `l` is the weighted sum of the data projected onto the
`l`th loading column. The modality index is shared by its weight, variance, data and loading. -/
noncomputable def projectedScore {K d n : ℕ} {m : Fin K → ℕ}
    (W : ∀ k, Matrix (Fin (m k)) (Fin d) ℝ) (v : Fin K → ℝ≥0) (α : Fin K → ℝ)
    (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) (l : Fin d) : Fin n → ℝ :=
  ∑ k, (α k / (v k : ℝ)) • ((Y k).transpose.mulVec fun j ↦ W k j l)

/-- Chen et al., Theorem 1: after normalizing the powered observation densities against the
product spatial Gaussian prior, the latent rows are independent Gaussians. Their common
covariance is the inverse of the updated precision and each mean is that covariance applied
to its own projected score. In the paper's notation `P = 2A`. Substitution of fitted parameters
gives the reported posterior mean (equation (6)), not an existence claim for a fit. One
modality with unit weight recovers the untempered single-modality law (Corollary 1). -/
theorem_wanted spatialMultimodalPCAPosterior {S : Type*} {K d n : ℕ+} {m : Fin K → ℕ}
    (sites : Fin n → S) (kernel : S → S → ℝ)
    (hcov : (Matrix.of fun i j ↦ kernel (sites i) (sites j)).PosDef)
    (W : ∀ k : Fin K, Matrix (Fin (m k)) (Fin d) ℝ) (hW : ∀ k, (W k).transpose * W k = 1)
    (v : Fin K → ℝ≥0) (hv : ∀ k, 0 < v k) (α : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (Y : ∀ k, Matrix (Fin (m k)) (Fin n) ℝ) :
    let cov := Matrix.of fun i j ↦ kernel (sites i) (sites j)
    let P := posteriorPrecision cov v α
    let μ := fun l : Fin d ↦ WithLp.toLp 2 (P⁻¹.mulVec (projectedScore W v α Y l))
    let joint := weightedLatentJoint cov W v α Y
    let evidence := joint Set.univ
    let posterior := evidence⁻¹ • joint
    0 < evidence ∧ evidence < ⊤ ∧ P.PosDef ∧ posterior Set.univ = 1 ∧
      posterior = Measure.pi (fun l ↦ multivariateGaussian (μ l) P⁻¹) ∧
      iIndepFun (fun l (z : Fin d → EuclideanSpace ℝ (Fin n)) ↦ z l) posterior ∧
      ∀ l, posterior.map (fun z ↦ z l) = multivariateGaussian (μ l) P⁻¹ ∧
        (∫ z, z l ∂posterior) = μ l

end ProbabilityTheory.SpatialMultimodalPCA
