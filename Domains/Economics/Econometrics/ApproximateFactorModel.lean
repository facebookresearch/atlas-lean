/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

/-!
# The approximate factor model of large dimensions and its principal components estimator

Bai's factor model: for `i = 1, …, N` and `t = 1, …, T`,

`X i t = ⟪λ i, F t⟫ + e i t`,

with `r` unobserved factors `F t`, nonrandom loadings `λ i` and idiosyncratic errors `e i t`.
`commonComponent` is `⟪λ i, F t⟫`, and `observed` is the data. In matrix form the data matrix
is `T × N`, as `dataMatrix` builds it.

The principal components estimator minimizes `(N T)⁻¹ ∑ (X i t - ⟪λ i, F t⟫)²` over loadings
and factors subject to `Fᵀ F / T = 1`. `Domains.Economics.PrincipalComponents` proves that its
solution is `√T` times the eigenvectors of `X Xᵀ` for the `r` largest eigenvalues, with
`Λ̃ᵀ = F̃ᵀ X / T`; `pcFactors`, `pcLoadings` and `pcCommon` are those three matrices, built from
an orthonormal eigenbasis of `X Xᵀ` as that theorem takes one, and `eigenvalueMatrix` is the
diagonal matrix `V_NT` of the `r` largest eigenvalues of `(N T)⁻¹ X Xᵀ` in decreasing order.

`BaiAssumptions` collects the source's Assumptions A to G. They are asymptotic, so they are
stated along a *path* of sample sizes: `size n = (bigN n, bigT n)` with `min (bigN n) (bigT n)`
tending to infinity, as the page's "limits as `N, T → ∞` are simultaneous" says. A path
restricted further, by a condition such as `√N / T → 0`, is a path satisfying that condition in
addition; the structure does not impose one. The data at index `n` live on one probability
space `Ω`, as in `MathlibExt.Probability.Statistics.Survival.CoxAsymptoticsVector`.

Vectors of factors and loadings are `EuclideanSpace ℝ (Fin r)`, so that `‖·‖` is the Euclidean
norm the source uses; matrices carry the Frobenius norm `(tr AᵀA)^(1/2)`, which is the source's
`‖A‖`. Convergence in probability is `MeasureTheory.TendstoInMeasure` and convergence in
distribution `MeasureTheory.TendstoInDistribution`, both at `Filter.atTop` along the path.

This module defines; it proves nothing about the estimator. The source's limit theorems are the
separate pages *Asymptotic normality of estimated factors* and *Limiting distributions of
loadings and common components*.

## References

[J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, model (2)–(3), the
principal components estimator, the limit concepts and Assumptions A–D; §3, Assumptions
E–G)][bai2003inferential].
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Economics.FactorModel

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.Frobenius Topology

variable {Ω : Type*} {r N T : ℕ}

/-! ### The model -/

/-- The common component `C i t = ⟪λ i, F t⟫` of the factor model: the part of the data
explained by the factors.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, model (2))][bai2003inferential]. -/
noncomputable def commonComponent (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (i : Fin N) (t : Fin T) : ℝ :=
  inner ℝ (lam i) (F t)

/-- The observed data `X i t = ⟪λ i, F t⟫ + e i t` of the factor model.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, model (2))][bai2003inferential]. -/
noncomputable def observed (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ)
    (i : Fin N) (t : Fin T) : ℝ :=
  commonComponent lam F i t + e i t

/-- The data as the `T × N` matrix `X` of the source, whose `(t, i)` entry is `X i t`.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, model (3))][bai2003inferential]. -/
noncomputable def dataMatrix (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ) :
    Matrix (Fin T) (Fin N) ℝ :=
  fun t i => observed lam F e i t

/-- The factors as the `T × r` matrix `F⁰` of the source.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, model (3))][bai2003inferential]. -/
def factorMatrix (F : Fin T → EuclideanSpace ℝ (Fin r)) : Matrix (Fin T) (Fin r) ℝ :=
  fun t k => F t k

/-- The loadings as the `N × r` matrix `Λ⁰` of the source.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions*
(§2, model (3))][bai2003inferential]. -/
def loadingMatrix (lam : Fin N → EuclideanSpace ℝ (Fin r)) : Matrix (Fin N) (Fin r) ℝ :=
  fun i k => lam i k

/-- The data matrix is the common component plus the errors, `X = F⁰ Λ⁰ᵀ + e`, the source's
matrix form of the model.

Source: derived here. -/
theorem dataMatrix_eq (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ) :
    dataMatrix lam F e =
      factorMatrix F * (loadingMatrix lam)ᵀ + Matrix.of fun t i => e i t := by
  ext t i
  simp [dataMatrix, observed, commonComponent, factorMatrix, loadingMatrix, Matrix.mul_apply,
    PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-! ### The principal components estimator -/

/-- The estimated factors `F̃`: `√T` times the eigenvectors of `X Xᵀ` for its `r` largest
eigenvalues, as the `T × r` matrix whose `j`-th column is `√T • v j`. The family `v` is an
orthonormal eigenbasis of `X Xᵀ` ordered by decreasing eigenvalue, which is what
`Domains.Economics.PrincipalComponents` takes; it is a solution of the least-squares problem
with `Fᵀ F / T = 1`.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def pcFactors (hrT : r ≤ T) (v : Fin T → EuclideanSpace ℝ (Fin T)) :
    Matrix (Fin T) (Fin r) ℝ :=
  fun t j => Real.sqrt (T : ℝ) * v (Fin.castLE hrT j) t

/-- The estimated loadings `Λ̃`, the `N × r` matrix with `Λ̃ᵀ = F̃ᵀ X / T`.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def pcLoadings (X : Matrix (Fin T) (Fin N) ℝ) (Ftilde : Matrix (Fin T) (Fin r) ℝ) :
    Matrix (Fin N) (Fin r) ℝ :=
  ((T : ℝ)⁻¹ • (Ftildeᵀ * X))ᵀ

/-- The estimated common components `C̃ = F̃ Λ̃ᵀ`, as a `T × N` matrix.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def pcCommon (Ftilde : Matrix (Fin T) (Fin r) ℝ)
    (Lamtilde : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin T) (Fin N) ℝ :=
  Ftilde * Lamtildeᵀ

/-- The matrix `V_NT`: the diagonal matrix of the `r` largest eigenvalues of `(N T)⁻¹ X Xᵀ` in
decreasing order. The eigenvalues `lam` are those of `X Xᵀ` in decreasing order, as Mathlib's
`LinearMap.IsSymmetric.eigenvalues` orders them, so the `j`-th diagonal entry is
`(N T)⁻¹ * lam j`.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
defining the principal components estimator)][bai2003inferential]. -/
noncomputable def eigenvalueMatrix (N : ℕ) (hrT : r ≤ T) (lam : Fin T → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun j => ((N : ℝ) * (T : ℝ))⁻¹ * lam (Fin.castLE hrT j)

/-! ### A path of sample sizes -/

/-- A path of sample sizes along which the source's limits are taken: the pair
`(bigN n, bigT n)` with `min (bigN n) (bigT n) → ∞`, so that `N` and `T` go to infinity
simultaneously. A path restricted by a further condition, such as `√N / T → 0`, satisfies that
condition in addition.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, the paragraph
on the limit concepts)][bai2003inferential]. -/
structure IsSizePath (bigN bigT : ℕ → ℕ) : Prop where
  /-- Both sample sizes grow without bound along the path. -/
  tendsto_min : Tendsto (fun n => min (bigN n) (bigT n)) atTop atTop

/-! ### Assumptions A to G -/

/-- **Bai's Assumptions A to G** for the approximate factor model along a path of sample sizes.

The data at index `n` of the path are the factors `F n ω t`, the nonrandom loadings
`lam n i` and the errors `e n ω i t`, on one probability space `Ω`; `M` is the constant the
source fixes throughout, `lamBar` the bound on the loadings, `sigF` and `sigLam` the limits
`Σ_F` and `Σ_Λ`, and `gamma`, `tau`, `tauJoint`, `capGamma` and `capPhi` the quantities the
source's conditions name. Each field is one clause of the source:

* `A`: `E‖F_t‖⁴ ≤ M`, and `T⁻¹ ∑_t F_t F_tᵀ → Σ_F` in probability, with `Σ_F` positive
  definite;
* `B`: `‖λ_i‖ ≤ lamBar`, and `‖Λᵀ Λ / N - Σ_Λ‖ → 0`, with `Σ_Λ` positive definite;
* `C`: `E e_it = 0`, `E|e_it|⁸ ≤ M`, and the five bounds on the averaged correlations, with
  `gamma` the time correlations `γ_N(s,t)`, `tau` the cross-section bound `|τ_ij|` and
  `tauJoint` the joint correlations `τ_ij,ts`;
* `D`: `E(N⁻¹ ∑_i ‖T^{-1/2} ∑_t F_t e_it‖²) ≤ M`;
* `E`: `∑_s |γ_N(s,t)| ≤ M` for each `t`, and `∑_k |τ_ki| ≤ M` for each `i`;
* `F`: the two bounds of the source's Assumption F, and its two central limit theorems, with
  limiting covariances `capGamma t` and `capPhi i`;
* `G`: the eigenvalues of `Σ_Λ Σ_F` are distinct.

Source: [J. Bai, *Inferential Theory for Factor Models of Large Dimensions* (§2, Assumptions
A–D; §3, Assumptions E–G)][bai2003inferential]. -/
structure BaiAssumptions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℕ) (bigN bigT : ℕ → ℕ)
    (F : (n : ℕ) → Ω → Fin (bigT n) → EuclideanSpace ℝ (Fin r))
    (lam : (n : ℕ) → Fin (bigN n) → EuclideanSpace ℝ (Fin r))
    (e : (n : ℕ) → Ω → Fin (bigN n) → Fin (bigT n) → ℝ)
    (M lamBar : ℝ) (sigF sigLam : Matrix (Fin r) (Fin r) ℝ)
    (gamma : (n : ℕ) → Fin (bigT n) → Fin (bigT n) → ℝ)
    (tau : (n : ℕ) → Fin (bigN n) → Fin (bigN n) → ℝ)
    (tauJoint : (n : ℕ) → Fin (bigN n) → Fin (bigN n) → Fin (bigT n) → Fin (bigT n) → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (capGamma capPhi : (n : ℕ) → ℕ → Matrix (Fin r) (Fin r) ℝ) : Prop where
  /-- The sizes grow simultaneously. -/
  path : IsSizePath bigN bigT
  /-- A: the fourth moment of the factors is bounded by `M`. -/
  A_moment : ∀ n t, ∫ ω, ‖F n ω t‖ ^ 4 ∂P ≤ M
  /-- A: the sample second moment of the factors converges in probability to `Σ_F`. -/
  A_limit : ∀ j k : Fin r, TendstoInMeasure P
    (fun n ω => (bigT n : ℝ)⁻¹ * ∑ t, F n ω t j * F n ω t k) atTop (fun _ => sigF j k)
  /-- A: the limit is positive definite. -/
  A_posDef : sigF.PosDef
  /-- B: the loadings are bounded. -/
  B_bound : ∀ n i, ‖lam n i‖ ≤ lamBar
  /-- B: the sample second moment of the loadings converges to `Σ_Λ`. -/
  B_limit : Tendsto
    (fun n => ‖(bigN n : ℝ)⁻¹ • ((loadingMatrix (lam n))ᵀ * loadingMatrix (lam n)) - sigLam‖)
    atTop (𝓝 0)
  /-- B: the limit is positive definite. -/
  B_posDef : sigLam.PosDef
  /-- C: the errors are centred. -/
  C_mean : ∀ n i t, ∫ ω, e n ω i t ∂P = 0
  /-- C: their eighth moments are bounded by `M`. -/
  C_moment : ∀ n i t, ∫ ω, |e n ω i t| ^ 8 ∂P ≤ M
  /-- C: `gamma` is the time correlation `γ_N(s, t) = E(N⁻¹ ∑_i e_is e_it)`. -/
  C_gamma : ∀ n s t, gamma n s t =
    ∫ ω, (bigN n : ℝ)⁻¹ * ∑ i, e n ω i s * e n ω i t ∂P
  /-- C: the diagonal time correlations are bounded by `M`. -/
  C_gamma_diag : ∀ n s, |gamma n s s| ≤ M
  /-- C: the averaged time correlations are bounded by `M`. -/
  C_gamma_sum : ∀ n, (bigT n : ℝ)⁻¹ * ∑ s, ∑ t, |gamma n s t| ≤ M
  /-- C: `tau` dominates the cross-section correlations `τ_ij,t = E(e_it e_jt)`. -/
  C_tau : ∀ n i j t, |∫ ω, e n ω i t * e n ω j t ∂P| ≤ |tau n i j|
  /-- C: the averaged cross-section correlations are bounded by `M`. -/
  C_tau_sum : ∀ n, (bigN n : ℝ)⁻¹ * ∑ i, ∑ j, |tau n i j| ≤ M
  /-- C: `tauJoint` is the joint correlation `τ_ij,ts = E(e_it e_js)`. -/
  C_tauJoint : ∀ n i j t s, tauJoint n i j t s = ∫ ω, e n ω i t * e n ω j s ∂P
  /-- C: the averaged joint correlations are bounded by `M`. -/
  C_tauJoint_sum : ∀ n, ((bigN n : ℝ) * (bigT n : ℝ))⁻¹ *
    ∑ i, ∑ j, ∑ t, ∑ s, |tauJoint n i j t s| ≤ M
  /-- C: the fourth moment of the centred cross-sectional average is bounded by `M`. -/
  C_fourth : ∀ n s t, ∫ ω, |(bigN n : ℝ) ^ (-(1 : ℝ) / 2) *
    ∑ i, (e n ω i s * e n ω i t - ∫ ω', e n ω' i s * e n ω' i t ∂P)| ^ 4 ∂P ≤ M
  /-- D: the averaged squared factor-error cross moments are bounded by `M`. -/
  D_bound : ∀ n, ∫ ω, (bigN n : ℝ)⁻¹ *
    ∑ i, ‖(bigT n : ℝ) ^ (-(1 : ℝ) / 2) • ∑ t, e n ω i t • F n ω t‖ ^ 2 ∂P ≤ M
  /-- E: the time correlations are summable in `s`, uniformly in `t`. -/
  E_gamma : ∀ n t, ∑ s, |gamma n s t| ≤ M
  /-- E: the cross-section correlations are summable in `k`, uniformly in `i`. -/
  E_tau : ∀ n i, ∑ k, |tau n k i| ≤ M
  /-- F: the first bound of the source's Assumption F, for each `t`. -/
  F_bound₁ : ∀ n t, ∫ ω, ‖((bigN n : ℝ) * (bigT n : ℝ)) ^ (-(1 : ℝ) / 2) •
      ∑ s, ∑ k, (e n ω k s * e n ω k t - ∫ ω', e n ω' k s * e n ω' k t ∂P) • F n ω s‖ ^ 2 ∂P
    ≤ M
  /-- F: the second bound of the source's Assumption F. -/
  F_bound₂ : ∀ n, ∫ ω, ‖((bigN n : ℝ) * (bigT n : ℝ)) ^ (-(1 : ℝ) / 2) •
      ∑ t, ∑ k, (inner ℝ (lam n k) (F n ω t) * e n ω k t) • F n ω t‖ ^ 2 ∂P ≤ M
  /-- F: for each `t`, the cross-sectional average of the loading-weighted errors is
  asymptotically normal with covariance `capGamma`. -/
  F_clt_cross : ∀ (tIdx : ℕ) (Z : Ω' → EuclideanSpace ℝ (Fin r)),
    HasLaw Z (multivariateGaussian 0 (capGamma tIdx 0)) P' →
    TendstoInDistribution
      (fun n ω => (bigN n : ℝ) ^ (-(1 : ℝ) / 2) •
        ∑ i, (if h : tIdx < bigT n then e n ω i ⟨tIdx, h⟩ else 0) • lam n i)
      atTop Z (fun _ => P) P'
  /-- F: for each `i`, the time average of the factor-weighted errors is asymptotically normal
  with covariance `capPhi`. -/
  F_clt_time : ∀ (iIdx : ℕ) (Z : Ω' → EuclideanSpace ℝ (Fin r)),
    HasLaw Z (multivariateGaussian 0 (capPhi iIdx 0)) P' →
    TendstoInDistribution
      (fun n ω => (bigT n : ℝ) ^ (-(1 : ℝ) / 2) •
        ∑ t, (if h : iIdx < bigN n then e n ω ⟨iIdx, h⟩ t else 0) • F n ω t)
      atTop Z (fun _ => P) P'
  /-- G: the eigenvalues of `Σ_Λ Σ_F` are distinct. -/
  G_distinct : ∀ hs : (sigLam * sigF).toEuclideanLin.IsSymmetric,
    Function.Injective (hs.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := r)))

end Domains.Economics.FactorModel
