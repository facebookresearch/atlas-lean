/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.Probability.Distributions.Gamma
public import MathlibExt.Probability.Distributions.InverseGamma

@[expose] public section

namespace WantedExt.Biology.FactorLoadingRegressionWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open scoped ENNReal

/-- The cumulative product `τ_r = δ_0 δ_1 ⋯ δ_r` of the increments up to factor `r` (factors
numbered from zero). -/
noncomputable def shrinkage {k : ℕ} (δ : Fin k → ℝ) (r : Fin k) : ℝ :=
  ∏ h ∈ Finset.univ.filter (fun h => h ≤ r), δ h

/-- The environments-by-factors matrix whose entry `(j, r)` is `∑ l, (W_l a_{l,r})_j`: the covariate
regression of factor `r`'s loadings, evaluated at environment `j`. -/
noncomputable def loadingMean {t k L : ℕ} {d : Fin L → ℕ}
    (W : (l : Fin L) → Matrix (Fin t) (Fin (d l)) ℝ)
    (A : (l : Fin L) → Fin k → EuclideanSpace ℝ (Fin (d l))) :
    Matrix (Fin t) (Fin k) ℝ :=
  fun j r => ∑ l, (W l *ᵥ (A l r).ofLp) j

/-- Restriction to measured entries; unmeasured entries are absent from the observation vector. -/
def observations {n t : ℕ} (mask : Fin n → Fin t → Bool)
    (Y : Matrix (Fin n) (Fin t) ℝ) :
    {ij : Fin n × Fin t // mask ij.1 ij.2 = true} → ℝ :=
  fun ij => Y ij.1.1 ij.1.2

/-- The environmental factor hierarchy and its genetic-value prediction maps: `Y = F Λ + E`; the
`k + t` independent univariate mixed models with their Gaussian laws; loading rows
`Λ = ∑ l, W_l a_l + ε` with Gaussian coefficient and residual laws given the scales, precisions and
increments; inverse-gamma scale, `Gamma(ν/2, ν/2)` precision and Gamma increment priors; and the
predictions `G_on = F (∑ l, W_nl a_l)ᵀ`, `F_n = K_no K⁻¹ F` and `G_nn = F_n (∑ l, W_nl a_l)ᵀ`.
The scale index `group` permits either shared or factor-specific regression variances. -/
structure Model (n m t v k L p s : ℕ) (d : Fin L → ℕ)
    (group : Fin L → Fin k → Fin s)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z K : Matrix (Fin n) (Fin n) ℝ)
    (Kno : Matrix (Fin m) (Fin n) ℝ)
    (W : (l : Fin L) → Matrix (Fin t) (Fin (d l)) ℝ)
    (Wn : (l : Fin L) → Matrix (Fin v) (Fin (d l)) ℝ)
    (bF : Fin k → EuclideanSpace ℝ (Fin p))
    (bR : Fin t → EuclideanSpace ℝ (Fin p))
    (gF eF : Fin k → ℝ) (gR eR : Fin t → ℝ)
    (a b ν : ℝ) (δshape δrate : Fin k → ℝ) where
  P : Measure ℝ
  probability : IsProbabilityMeasure P
  F : ℝ → Matrix (Fin n) (Fin k) ℝ
  E : ℝ → Matrix (Fin n) (Fin t) ℝ
  Y : ℝ → Matrix (Fin n) (Fin t) ℝ
  Λ : ℝ → Matrix (Fin k) (Fin t) ℝ
  uF : Fin k → ℝ → EuclideanSpace ℝ (Fin n)
  noiseF : Fin k → ℝ → EuclideanSpace ℝ (Fin n)
  uR : Fin t → ℝ → EuclideanSpace ℝ (Fin n)
  noiseR : Fin t → ℝ → EuclideanSpace ℝ (Fin n)
  A : (l : Fin L) → Fin k → ℝ → EuclideanSpace ℝ (Fin (d l))
  ε : Fin k → ℝ → EuclideanSpace ℝ (Fin t)
  σ2 : ℝ → Fin s → ℝ
  ψ : ℝ → Fin t → Fin k → ℝ
  δ : ℝ → Fin k → ℝ
  Fn : ℝ → Matrix (Fin m) (Fin k) ℝ
  Gon : ℝ → Matrix (Fin n) (Fin v) ℝ
  Gnn : ℝ → Matrix (Fin m) (Fin v) ℝ
  measurable_F : Measurable F
  measurable_E : Measurable E
  measurable_Y : Measurable Y
  measurable_Λ : Measurable Λ
  measurable_uF : ∀ r, Measurable (uF r)
  measurable_noiseF : ∀ r, Measurable (noiseF r)
  measurable_uR : ∀ j, Measurable (uR j)
  measurable_noiseR : ∀ j, Measurable (noiseR j)
  measurable_A : ∀ l r, Measurable (A l r)
  measurable_ε : ∀ r, Measurable (ε r)
  measurable_σ2 : Measurable σ2
  measurable_ψ : Measurable ψ
  measurable_δ : Measurable δ
  measurable_Gon : Measurable Gon
  measurable_Gnn : Measurable Gnn
  factorization : ∀ᵐ ω ∂P, Y ω = F ω * Λ ω + E ω
  factor_mixed_model : ∀ r, ∀ᵐ ω ∂P, ∀ i,
    F ω i r = (toEuclideanLin X (bF r) +
      toEuclideanLin Z (uF r ω) + noiseF r ω).ofLp i
  residual_mixed_model : ∀ j, ∀ᵐ ω ∂P, ∀ i,
    E ω i j = (toEuclideanLin X (bR j) +
      toEuclideanLin Z (uR j ω) + noiseR j ω).ofLp i
  factor_genetic_law : ∀ r, P.map (uF r) = multivariateGaussian 0 (gF r • K)
  factor_noise_law : ∀ r, P.map (noiseF r) = multivariateGaussian 0 (eF r • 1)
  residual_genetic_law : ∀ j, P.map (uR j) = multivariateGaussian 0 (gR j • K)
  residual_noise_law : ∀ j, P.map (noiseR j) = multivariateGaussian 0 (eR j • 1)
  factor_noise_independent : ∀ r, IndepFun (uF r) (noiseF r) P
  residual_noise_independent : ∀ j, IndepFun (uR j) (noiseR j) P
  univariate_models_independent : iIndepFun
    (fun i : Fin k ⊕ Fin t => Sum.elim
      (fun r ω => (uF r ω, noiseF r ω))
      (fun j ω => (uR j ω, noiseR j ω)) i) P
  mixed_loading_independent : IndepFun
    (fun ω => ((fun r => (uF r ω, noiseF r ω)),
      (fun j => (uR j ω, noiseR j ω))))
    (fun ω => ((fun l r => A l r ω), (fun r => ε r ω), σ2 ω, ψ ω, δ ω)) P
  positive_hyperparameters : ∀ᵐ ω ∂P,
    (∀ q, 0 < σ2 ω q) ∧ (∀ j r, 0 < ψ ω j r) ∧ (∀ r, 0 < δ ω r)
  scale_prior : ∀ q, P.map (fun ω => σ2 ω q) = invGammaMeasure a b
  precision_prior : ∀ j r, P.map (fun ω => ψ ω j r) = gammaMeasure (ν / 2) (ν / 2)
  increment_prior : ∀ r,
    P.map (fun ω => δ ω r) = gammaMeasure (δshape r) (δrate r)
  hyperparameters_independent : iIndepFun
    (fun i : Fin s ⊕ ((Fin t × Fin k) ⊕ Fin k) =>
      Sum.elim (fun q ω => σ2 ω q)
        (Sum.elim (fun jr ω => ψ ω jr.1 jr.2) (fun r ω => δ ω r)) i) P
  coefficient_law : ∀ l r, ∀ᵐ h ∂P.map (fun ω => (σ2 ω, ψ ω, δ ω)),
    condDistrib (A l r) (fun ω => (σ2 ω, ψ ω, δ ω)) P h =
      multivariateGaussian 0 ((h.1 (group l r) * (shrinkage h.2.2 r)⁻¹) • 1)
  loading_noise_law : ∀ r, ∀ᵐ h ∂P.map (fun ω => (σ2 ω, ψ ω, δ ω)),
    condDistrib (ε r) (fun ω => (σ2 ω, ψ ω, δ ω)) P h =
      multivariateGaussian 0
        (diagonal (fun j => (h.2.1 j r)⁻¹ * (shrinkage h.2.2 r)⁻¹))
  regression_components_independent :
    ∀ᵐ h ∂P.map (fun ω => (σ2 ω, ψ ω, δ ω)),
      iIndepFun (fun i : ((l : Fin L) × (Fin k × Fin (d l))) ⊕ (Fin k × Fin t) =>
        Sum.elim (fun lr ω => (A lr.1 lr.2.1 ω).ofLp lr.2.2)
          (fun rj ω => (ε rj.1 ω).ofLp rj.2) i)
        (condDistrib (fun ω : ℝ => ω) (fun ω => (σ2 ω, ψ ω, δ ω)) P h)
  loading_regression : ∀ᵐ ω ∂P, ∀ r j,
    Λ ω r j = loadingMean W (fun l r => A l r ω) j r + (ε r ω).ofLp j
  old_genotype_prediction : ∀ᵐ ω ∂P,
    Gon ω = F ω * (loadingMean Wn (fun l r => A l r ω))ᵀ
  kriged_factors : ∀ᵐ ω ∂P, Fn ω = Kno * K⁻¹ * F ω
  new_genotype_prediction : ∀ᵐ ω ∂P,
    Gnn ω = Fn ω * (loadingMean Wn (fun l r => A l r ω))ᵀ

/-- Posterior-sample genetic prediction law conditional on the entries selected by `mask`. -/
noncomputable def posteriorPredictionLaw
    {n m t v k L p s : ℕ} {d : Fin L → ℕ} {group : Fin L → Fin k → Fin s}
    {X : Matrix (Fin n) (Fin p) ℝ} {Z K : Matrix (Fin n) (Fin n) ℝ}
    {Kno : Matrix (Fin m) (Fin n) ℝ}
    {W : (l : Fin L) → Matrix (Fin t) (Fin (d l)) ℝ}
    {Wn : (l : Fin L) → Matrix (Fin v) (Fin (d l)) ℝ}
    {bF : Fin k → EuclideanSpace ℝ (Fin p)}
    {bR : Fin t → EuclideanSpace ℝ (Fin p)}
    {gF eF : Fin k → ℝ} {gR eR : Fin t → ℝ}
    {a b ν : ℝ} {δshape δrate : Fin k → ℝ}
    (M : Model n m t v k L p s d group X Z K Kno W Wn bF bR gF eF gR eR
      a b ν δshape δrate)
    (mask : Fin n → Fin t → Bool) :=
  letI := M.probability
  condDistrib (fun ω => ((fun i j => M.Gon ω i j), (fun i j => M.Gnn ω i j)))
    (fun ω => observations mask (M.Y ω)) M.P

/-- **Environmental factor-loading regression and prediction** (Hu, Rincent and Runcie,
*MegaLMM improves genomic predictions in new environments using environmental covariates*,
Genetics (2024), iyae171, https://doi.org/10.1093/genetics/iyae171, Materials and methods,
Equations 1–5).

Construct the hierarchical factor model and its posterior-sample genetic predictions for old
and new genotypes. `Model` records the factorization, the `k + t` independent univariate mixed
models, the Gaussian environmental regression conditional on scales and precisions, inverse-gamma
scale priors, gamma precision priors, and multiplicative-gamma shrinkage. `Gon` uses the new
covariate designs; `Gnn` uses the kriged factors `Kno * K⁻¹ * F`. Measured entries are selected by
`observations`; the law of `Gon` and `Gnn` given them is `posteriorPredictionLaw`.

The finite dimensions and positive parameters ensure proper Gaussian and gamma laws. `K` is
positive definite, so its inverse is an ordinary inverse. Gamma arguments are shape and rate;
`δshape` and `δrate` specify the increment priors without asserting realized monotonic shrinkage.
The source instance is `δshape r = if r.val = 0 then α₁ else α₂` and
`δrate r = if r.val = 0 then β₁ else β₂`, with all four parameters positive.
The index map `group` specifies scale sharing: `s = L` and `group l r = l` gives the shared
`σ²_l` convention; distinct groups give `σ²_lk`. The paper fits the posterior by Gibbs sampling;
no convergence or computational-efficiency claim is part of this model specification. -/
public def_wanted model (n m t v k L p s : ℕ)
    (hn : 0 < n) (ht : 0 < t) (hk : 0 < k) (hL : 0 < L)
    (d : Fin L → ℕ) (group : Fin L → Fin k → Fin s)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.PosDef) (Kno : Matrix (Fin m) (Fin n) ℝ)
    (W : (l : Fin L) → Matrix (Fin t) (Fin (d l)) ℝ)
    (Wn : (l : Fin L) → Matrix (Fin v) (Fin (d l)) ℝ)
    (bF : Fin k → EuclideanSpace ℝ (Fin p))
    (bR : Fin t → EuclideanSpace ℝ (Fin p))
    (gF eF : Fin k → ℝ) (gR eR : Fin t → ℝ)
    (hgF : ∀ r, 0 < gF r) (heF : ∀ r, 0 < eF r)
    (hgR : ∀ j, 0 < gR j) (heR : ∀ j, 0 < eR j)
    (a b ν : ℝ) (ha : 0 < a) (hb : 0 < b) (hν : 0 < ν)
    (δshape δrate : Fin k → ℝ) (hδshape : ∀ r, 0 < δshape r)
    (hδrate : ∀ r, 0 < δrate r) :
    Model n m t v k L p s d group X Z K Kno W Wn bF bR gF eF gR eR
      a b ν δshape δrate

end WantedExt.Biology.FactorLoadingRegressionWanted
