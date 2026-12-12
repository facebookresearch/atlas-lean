/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BOLTLMM
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Eigen-rotation of the linear mixed model

The linear mixed model of association testing writes the phenotypes $y \in \mathbb{R}^n$ as
$y = X b + u + \varepsilon$, with a design $X$ (covariates and the tested SNP), fixed effects $b$,
random effects $u \sim \mathcal{N}_n(0, \lambda\tau^{-1} K)$ for a relatedness matrix $K$, and
independent errors $\varepsilon \sim \mathcal{N}_n(0, \tau^{-1} I_n)$, where $\tau > 0$ is the
residual precision and $\lambda \ge 0$ the variance ratio. The exact method of Zhou and Stephens
needs one eigendecomposition of the relatedness matrix, after which each tested SNP needs one
matrix and vector multiplication. With an eigendecomposition $K = U \operatorname{diag}(d) U^\top$
and the rotated coordinates $\tilde y = U^\top y$, $\tilde X = U^\top X$, the covariance becomes
diagonal and the log-likelihood a weighted sum. This module states the rotation and what follows
from it for a fixed variance ratio, for the model
`MathlibExt.Biology.StatisticalGenetics.BOLTLMM.Model` with $\sigma_g^2 = \lambda/\tau$ and
$\sigma_e^2 = 1/\tau$.

## Main definitions

* `rotatedLogLik d yt Xt lam b τ`: the log-likelihood in rotated coordinates,
  $\frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_i \log(\lambda d_i + 1) - \frac\tau2 \sum_i
  (\tilde y_i - (\tilde X b)_i)^2 / (\lambda d_i + 1)$.

## Main results

* `logLik_eq_rotatedLogLik`: for a model with relatedness matrix $K = U \operatorname{diag}(d)
  U^\top$, $U^\top U = I_n$, and variances $\sigma_g^2 = \lambda/\tau$, $\sigma_e^2 = 1/\tau$ with
  $\tau > 0$, the marginal log-likelihood of the mean $X b$ is `rotatedLogLik` of the rotated data.
* `map_rotate_eq_multivariateGaussian`: for $K$ as above and positive semidefinite, $\lambda \ge 0$,
  $\tau > 0$ and independent $u \sim \mathcal{N}_n(0, \lambda\tau^{-1}K)$,
  $\varepsilon \sim \mathcal{N}_n(0, \tau^{-1}I_n)$, the data $X b + u + \varepsilon$ rotate to
  $\tilde X b + \tilde e$ with $\tilde e = U^\top(u + \varepsilon) \sim
  \mathcal{N}_n(0, \tau^{-1}(\lambda \operatorname{diag}(d) + I_n))$.
* `rotatedLogLik_le_wls`: for $K$ as above and positive semidefinite, $\lambda \ge 0$, $X$ of full
  column rank and $y$ outside its column space, the weighted residual sum of squares
  $\mathrm{RSS}_w$ at the weighted least-squares estimate $\hat b$ (weights
  $(\lambda d_i + 1)^{-1}$) is positive, $\hat b$ is the generalized least-squares estimate of the
  model, and `rotatedLogLik` is maximal over $b$ and $\tau > 0$ exactly at $\hat b$ and
  $\tau = n / \mathrm{RSS}_w$.
* `rss_eq_zero_iff_mem_range`: for $K$ as above and positive semidefinite and $X$ of full column
  rank, $\mathrm{RSS}_w(\lambda) = 0$ for some $\lambda \ge 0$, or for every $\lambda \ge 0$,
  exactly when $y$ is in the column space of $X$; then, for $n \ge 1$, `rotatedLogLik` tends to
  $+\infty$ as $\tau \to \infty$ and has no maximizer.

## Implementation notes

The design is any real $n \times p$ matrix $X$; the source's $[W\ x]$, with covariates $W$ and
genotypes $x$, is the case $b = (\alpha, \beta)$. The eigendecomposition is a hypothesis: a matrix
$U$ with $U^\top U = I_n$ and $K = U \operatorname{diag}(d) U^\top$; for a positive semidefinite $K$
the $d_i$ are then nonnegative, so every weight $\lambda d_i + 1$ is positive. The log-likelihood
is that of `MathlibExt.Biology.StatisticalGenetics.BOLTLMM.Model.logLik`, the log of the
$\mathcal{N}_n(X b, V)$ density with $V = \sigma_g^2 K + \sigma_e^2 I_n$; the source's
parameters are $\lambda = \sigma_g^2/\sigma_e^2$ and $\tau = 1/\sigma_e^2$. The weighted
least-squares estimate is written with
`MathlibExt.Probability.Statistics.GeneralizedLeastSquares.glsMatrix` of the rotated design and
the diagonal covariance $\operatorname{diag}(\lambda d_i + 1)$.

Not formalized: the costs of the method (one $O(n^3)$ eigendecomposition, one $O(n^2)$ product per
SNP, $O(n)$ per optimization step), the numerical search over $\lambda$, and the resulting tests
of $\beta = 0$.

## References

* X. Zhou and M. Stephens, "Genome-wide efficient mixed-model analysis for association
  studies", Nature Genetics 44(7) (2012), 821–824, doi:10.1038/ng.2310 (not read);
  read in the author manuscript, PMC3386377: Introduction, Results and Table 1. The Online Methods
  and the supplementary material, which derive the method, were not read.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.StatisticalGenetics.EigenRotationLMM

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.StatisticalGenetics.BOLTLMM
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares (glsMatrix)

variable {n p : ℕ}

/-- **Log-likelihood of the linear mixed model in rotated coordinates.** Let $d, \tilde y \in
\mathbb{R}^n$ (the eigenvalues of a relatedness matrix and the rotated phenotypes), let $\tilde X$
be a real $n \times p$ matrix (the rotated design), $b \in \mathbb{R}^p$ (the fixed effects), and
$\lambda$ and $\tau$ real numbers (the variance ratio and the residual precision). The rotated
log-likelihood is

$$\ell(\lambda, b, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_{i=1}^n
\log(\lambda d_i + 1) - \frac\tau2 \sum_{i=1}^n
\frac{(\tilde y_i - (\tilde X b)_i)^2}{\lambda d_i + 1}.$$

It is meant for $\tau > 0$ and every $\lambda d_i + 1 > 0$. Otherwise a quotient by $0$ is $0$, and
the logarithm of a real $x$ is $\log |x|$, with $\log 0 = 0$.

Source: introduced here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient
mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824,
doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one
eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript
PMC3386377, the version read); its derivation, in their Online Methods, was not read. -/
noncomputable def rotatedLogLik (d yt : Fin n → ℝ) (Xt : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (b : Fin p → ℝ) (τ : ℝ) : ℝ :=
  n / 2 * Real.log (τ / (2 * Real.pi)) - (∑ i, Real.log (lam * d i + 1)) / 2 -
    τ / 2 * ∑ i, (yt i - (Xt *ᵥ b) i) ^ 2 / (lam * d i + 1)

/-- For $U^\top U = I_n$: $a\,U \operatorname{diag}(d) U^\top + c\,I_n =
U \operatorname{diag}(a d_i + c) U^\top$. -/
private theorem conj_diagonal_add {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (d : Fin n → ℝ) (a c : ℝ) :
    a • (U * diagonal d * Uᵀ) + c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * diagonal (fun i => a * d i + c) * Uᵀ := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have : diagonal (fun i => a * d i + c) = a • diagonal d + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [diagonal, h]
  rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hU']

/-- For $U^\top U = I_n$: $\det(U A U^\top) = \det A$. -/
private theorem det_conj_orth {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) : (U * A * Uᵀ).det = A.det := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  rw [det_mul, det_mul, mul_comm (U.det), mul_assoc, ← det_mul, hU', det_one, mul_one]

/-- For $U^\top U = I_n$ and nonzero $v_i$: $(U \operatorname{diag}(v) U^\top)^{-1} =
U \operatorname{diag}(v_i^{-1}) U^\top$. -/
private theorem inv_conj_diagonal {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0) :
    (U * diagonal v * Uᵀ)⁻¹ = U * diagonal (fun i => (v i)⁻¹) * Uᵀ := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  refine Matrix.inv_eq_right_inv ?_
  calc U * diagonal v * Uᵀ * (U * diagonal (fun i => (v i)⁻¹) * Uᵀ)
      = U * (diagonal v * (Uᵀ * U) * diagonal (fun i => (v i)⁻¹)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
        rw [show (fun i => v i * (v i)⁻¹) = fun _ => (1 : ℝ) from
          funext fun i => mul_inv_cancel₀ (hv i), diagonal_one, Matrix.mul_one, hU']

/-- $r^\top U \operatorname{diag}(v) U^\top r = \sum_i v_i (U^\top r)_i^2$. -/
private theorem dotProduct_conj_diagonal {U : Matrix (Fin n) (Fin n) ℝ} (v r : Fin n → ℝ) :
    r ⬝ᵥ ((U * diagonal v * Uᵀ) *ᵥ r) = ∑ i, v i * (Uᵀ *ᵥ r) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For $U^\top U = I_n$ and a positive semidefinite $K = U \operatorname{diag}(d) U^\top$, every
$d_i \ge 0$. -/
private theorem nonneg_of_posSemidef {K U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hK : K = U * diagonal d * Uᵀ) (hpsd : K.PosSemidef) (i : Fin n) :
    0 ≤ d i := by
  have h := hpsd.conjTranspose_mul_mul_same U
  have hD : Uᴴ * K * U = diagonal d := by
    rw [conjTranspose_eq_transpose_of_trivial, hK]
    calc Uᵀ * (U * diagonal d * Uᵀ) * U = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rw [hD] at h
  simpa using h.diag_nonneg (i := i)

/-- **The log-likelihood of the linear mixed model in eigen-rotated coordinates.** Let $K$ be a
real positive semidefinite $n \times n$ relatedness matrix with $K = U \operatorname{diag}(d)
U^\top$ for a real $n \times n$ matrix $U$ with $U^\top U = I_n$ and $d \in \mathbb{R}^n$. Consider
the linear mixed model with marginal covariance $V = \sigma_g^2 K + \sigma_e^2 I_n$, where
$\sigma_g^2 \ge 0$ and $\sigma_e^2 > 0$, and suppose $\sigma_g^2 = \lambda/\tau$ and
$\sigma_e^2 = 1/\tau$ for real $\lambda$ and $\tau > 0$, so that $V = \tau^{-1}(\lambda K + I_n)$.
Then for every real $n \times p$ matrix $X$, $y \in \mathbb{R}^n$ and $b \in \mathbb{R}^p$, the
log-likelihood of the mean $X b$,
$-\frac12\bigl(n \log 2\pi + \log\det V + (y - X b)^\top V^{-1} (y - X b)\bigr)$, equals

$$\frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_{i=1}^n \log(\lambda d_i + 1) - \frac\tau2
\sum_{i=1}^n \frac{(\tilde y_i - (\tilde X b)_i)^2}{\lambda d_i + 1},$$

where $\tilde y = U^\top y$ and $\tilde X = U^\top X$. For $X = [W\ x]$ and $b = (\alpha, \beta)$,
$(\tilde X b)_i = \tilde W_{i\cdot}\alpha + \tilde x_i \beta$ with $\tilde W = U^\top W$ and
$\tilde x = U^\top x$.

Source: derived here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient
mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824,
doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one
eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript
PMC3386377, the version read); its derivation, in their Online Methods, was not read. -/
theorem logLik_eq_rotatedLogLik {M : Model n} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hK : M.K = U * diagonal d * Uᵀ) {lam τ : ℝ} (hτ : 0 < τ)
    (hg : M.σg2 = lam / τ) (he : M.σe2 = 1 / τ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (b : Fin p → ℝ) :
    M.logLik y (X *ᵥ b) = rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b τ := by
  have hd := nonneg_of_posSemidef hU hK M.posSemidef_K
  have hlam : 0 ≤ lam := by
    have := M.σg2_nonneg
    rw [hg] at this
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hτ)
  have hw : ∀ i, 0 < lam * d i + 1 := fun i => by nlinarith [hd i]
  have hV : M.V = U * diagonal (fun i => (lam * d i + 1) / τ) * Uᵀ := by
    rw [Model.V, hK, conj_diagonal_add hU, hg, he]
    congr 2
    funext i
    field_simp
  have hv : ∀ i, (lam * d i + 1) / τ ≠ 0 := fun i => (div_pos (hw i) hτ).ne'
  rw [Model.logLik, hV, det_conj_orth hU, det_diagonal, inv_conj_diagonal hU hv,
    dotProduct_conj_diagonal, Real.log_prod (fun i _ => hv i)]
  have hr : ∀ i, (Uᵀ *ᵥ (y - X *ᵥ b)) i = (Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ b) i := fun i => by
    rw [mulVec_sub, ← mulVec_mulVec, Pi.sub_apply]
  simp only [hr, rotatedLogLik]
  have hlog : ∀ i, Real.log ((lam * d i + 1) / τ) = Real.log (lam * d i + 1) - Real.log τ :=
    fun i => Real.log_div (hw i).ne' hτ.ne'
  simp only [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Real.log_div hτ.ne' (by positivity), Finset.mul_sum]
  have hterm : ∀ i, ((lam * d i + 1) / τ)⁻¹ * ((Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ b) i) ^ 2 =
      τ * (((Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ b) i) ^ 2 / (lam * d i + 1)) := fun i => by
    field_simp
  simp only [hterm, ← Finset.mul_sum]
  ring

open scoped RealInnerProductSpace in
/-- The characteristic function of the image of a measure $\mu$ under a matrix $A$ at $t$ is that
of $\mu$ at $A^\top t$. -/
private theorem charFun_map_toEuclideanCLM (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    charFun (μ.map (toEuclideanCLM (𝕜 := ℝ) A)) t = charFun μ (toEuclideanCLM (𝕜 := ℝ) Aᵀ t) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  congr 3
  rw [real_inner_comm, inner_toEuclideanCLM, inner_toEuclideanCLM, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct_comm]

/-- **The rotated errors of the linear mixed model are Gaussian with diagonal covariance.** Let $K$
be a real positive semidefinite $n \times n$ matrix with $K = U \operatorname{diag}(d) U^\top$ for
a real $n \times n$ matrix $U$ with $U^\top U = I_n$ and $d \in \mathbb{R}^n$, and let
$\lambda \ge 0$ and $\tau > 0$. Let $u$ and $\varepsilon$ be independent random vectors in
$\mathbb{R}^n$ on a probability space, with $u \sim \mathcal{N}_n(0, \lambda\tau^{-1} K)$ and
$\varepsilon \sim \mathcal{N}_n(0, \tau^{-1} I_n)$. Then for every real $n \times p$ matrix $X$ and
$b \in \mathbb{R}^p$ the data $y = X b + u + \varepsilon$ satisfy
$U^\top y = \tilde X b + \tilde e$, where $\tilde X = U^\top X$ and
$\tilde e = U^\top(u + \varepsilon)$, and

$$\tilde e \sim \mathcal{N}_n\bigl(0, \tau^{-1}(\lambda \operatorname{diag}(d) + I_n)\bigr),$$

the Gaussian distribution with the diagonal covariance of entries $(\lambda d_i + 1)/\tau$.

Source: derived here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient
mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824,
doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one
eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript
PMC3386377, the version read); its derivation, in their Online Methods, was not read. -/
theorem map_rotate_eq_multivariateGaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {K U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hK : K = U * diagonal d * Uᵀ) (hpsd : K.PosSemidef) {lam τ : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 < τ) {u ε : Ω → EuclideanSpace ℝ (Fin n)} (hum : AEMeasurable u P)
    (hεm : AEMeasurable ε P) (hu : P.map u = multivariateGaussian 0 ((lam / τ) • K))
    (hε : P.map ε = multivariateGaussian 0 ((1 / τ) • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hind : u ⟂ᵢ[P] ε) (X : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) :
    (∀ ω, Uᵀ *ᵥ (X *ᵥ b + (u ω + ε ω).ofLp) =
        (Uᵀ * X) *ᵥ b + (toEuclideanCLM (𝕜 := ℝ) Uᵀ (u ω + ε ω)).ofLp) ∧
      P.map (fun ω => toEuclideanCLM (𝕜 := ℝ) Uᵀ (u ω + ε ω)) =
        multivariateGaussian 0 (diagonal fun i => (lam * d i + 1) / τ) := by
  refine ⟨fun ω => by rw [mulVec_add, mulVec_mulVec, ofLp_toEuclideanCLM], ?_⟩
  have hd := nonneg_of_posSemidef hU hK hpsd
  have hsum : AEMeasurable (fun ω => u ω + ε ω) P := hum.add hεm
  have hmap : P.map (fun ω => toEuclideanCLM (𝕜 := ℝ) Uᵀ (u ω + ε ω)) =
      (P.map (fun ω => u ω + ε ω)).map (toEuclideanCLM (𝕜 := ℝ) Uᵀ) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsum]
    rfl
  have : IsProbabilityMeasure (P.map (fun ω => u ω + ε ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsum).mpr inferInstance
  have hpsd1 : ((lam / τ) • K).PosSemidef := hpsd.smul (div_nonneg hlam hτ.le)
  have hpsd2 : ((1 / τ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  have hpsd3 : (diagonal fun i => (lam * d i + 1) / τ).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => div_nonneg (by nlinarith [hd i]) hτ.le
  rw [hmap]
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_toEuclideanCLM, transpose_transpose,
    hind.charFun_map_fun_add_eq_mul hum hεm, Pi.mul_apply, hu, hε,
    charFun_multivariateGaussian hpsd1, charFun_multivariateGaussian hpsd2,
    charFun_multivariateGaussian hpsd3, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hq : ∀ s : EuclideanSpace ℝ (Fin n),
      (s ⬝ᵥ ((lam / τ) • K) *ᵥ s) + (s ⬝ᵥ ((1 / τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ s) =
        s ⬝ᵥ (U * diagonal (fun i => (lam * d i + 1) / τ) * Uᵀ) *ᵥ s := by
    intro s
    rw [← dotProduct_add, ← add_mulVec, hK, conj_diagonal_add hU,
      show (fun i => lam / τ * d i + 1 / τ) = (fun i => (lam * d i + 1) / τ) from
        funext fun i => by ring]
  have key : ((toEuclideanCLM (𝕜 := ℝ) U) t).ofLp ⬝ᵥ ((lam / τ) • K) *ᵥ
        ((toEuclideanCLM (𝕜 := ℝ) U) t).ofLp +
      ((toEuclideanCLM (𝕜 := ℝ) U) t).ofLp ⬝ᵥ ((1 / τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        ((toEuclideanCLM (𝕜 := ℝ) U) t).ofLp =
      t.ofLp ⬝ᵥ (diagonal fun i => (lam * d i + 1) / τ) *ᵥ t.ofLp := by
    rw [hq, ofLp_toEuclideanCLM, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU,
      Matrix.mul_one, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU,
      one_mulVec]
  rw [← key]
  push_cast
  ring

/-! ### Weighted least squares in rotated coordinates -/

/-- The model with relatedness matrix $\operatorname{diag}(d)$, genetic variance $\lambda$ and
residual variance $1$, whose covariance is $\operatorname{diag}(\lambda d_i + 1)$. -/
private noncomputable def diagModel (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) {lam : ℝ}
    (hlam : 0 ≤ lam) : Model n where
  K := diagonal d
  σg2 := lam
  σe2 := 1
  posSemidef_K := posSemidef_diagonal_iff.mpr hd
  σg2_nonneg := hlam
  σe2_pos := one_pos

private theorem diagModel_V (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) {lam : ℝ} (hlam : 0 ≤ lam) :
    (diagModel d hd hlam).V = diagonal fun i => lam * d i + 1 := by
  ext i j
  by_cases h : i = j <;> simp [Model.V, diagModel, diagonal, h]

private theorem logLik_diagModel (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) {lam : ℝ}
    (hlam : 0 ≤ lam) (yt : Fin n → ℝ) (Xt : Matrix (Fin n) (Fin p) ℝ) (b : Fin p → ℝ) :
    (diagModel d hd hlam).logLik yt (Xt *ᵥ b) =
      -(n * Real.log (2 * Real.pi) + ∑ i, Real.log (lam * d i + 1) +
        ∑ i, (yt i - (Xt *ᵥ b) i) ^ 2 / (lam * d i + 1)) / 2 := by
  have hw : ∀ i, 0 < lam * d i + 1 := fun i => by nlinarith [hd i]
  have hinv : (diagonal fun i => lam * d i + 1)⁻¹ = diagonal fun i => (lam * d i + 1)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal,
      show (fun i => (lam * d i + 1) * (lam * d i + 1)⁻¹) = fun _ => (1 : ℝ) from
        funext fun i => mul_inv_cancel₀ (hw i).ne', diagonal_one]
  rw [Model.logLik, diagModel_V, det_diagonal, Real.log_prod (fun i _ => (hw i).ne'), hinv]
  congr 3
  simp only [dotProduct, mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem gls_diagModel (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) {lam : ℝ} (hlam : 0 ≤ lam)
    (yt : Fin n → ℝ) (Xt : Matrix (Fin n) (Fin p) ℝ) :
    (diagModel d hd hlam).gls Xt yt = glsMatrix Xt (diagonal fun i => lam * d i + 1) *ᵥ yt := by
  rw [Model.gls, diagModel_V, glsMatrix, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- For $d_i \ge 0$, $\lambda \ge 0$ and a design of full column rank, the weighted least-squares
estimate with weights $(\lambda d_i + 1)^{-1}$ minimizes the weighted residual sum of squares, and
uniquely. -/
private theorem wls_le (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) {lam : ℝ} (hlam : 0 ≤ lam)
    (yt : Fin n → ℝ) {Xt : Matrix (Fin n) (Fin p) ℝ} (hXt : Function.Injective Xt.mulVec)
    (b : Fin p → ℝ) :
    ∑ i, (yt i - (Xt *ᵥ (glsMatrix Xt (diagonal fun i => lam * d i + 1) *ᵥ yt)) i) ^ 2 /
        (lam * d i + 1) ≤ ∑ i, (yt i - (Xt *ᵥ b) i) ^ 2 / (lam * d i + 1) ∧
      (∑ i, (yt i - (Xt *ᵥ b) i) ^ 2 / (lam * d i + 1) =
          ∑ i, (yt i - (Xt *ᵥ (glsMatrix Xt (diagonal fun i => lam * d i + 1) *ᵥ yt)) i) ^ 2 /
            (lam * d i + 1) ↔ b = glsMatrix Xt (diagonal fun i => lam * d i + 1) *ᵥ yt) := by
  have h1 := Model.logLik_le_logLik_gls (M := diagModel d hd hlam) hXt yt b
  have h2 := Model.logLik_eq_logLik_gls_iff (M := diagModel d hd hlam) hXt yt b
  rw [logLik_diagModel, logLik_diagModel, gls_diagModel] at h1 h2
  constructor
  · linarith
  · rw [← h2]
    constructor <;> intro h <;> linarith

/-- For $U^\top U = I_n$, $U^\top X$ has full column rank when $X$ has. -/
private theorem injective_rotate {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : Function.Injective X.mulVec) :
    Function.Injective (Uᵀ * X).mulVec := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  intro b₁ b₂ h
  apply hX
  have h' := congrArg (U *ᵥ ·) h
  simpa [mulVec_mulVec, ← Matrix.mul_assoc, hU'] using h'

/-- For $\tau > 0$ the rotated log-likelihood is $\frac n2 \log\tau - \frac n2 \log 2\pi -
\frac12 \sum_i \log(\lambda d_i + 1) - \frac\tau2$ times the weighted residual sum of squares. -/
private theorem rotatedLogLik_eq (d yt : Fin n → ℝ) (Xt : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (b : Fin p → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    rotatedLogLik d yt Xt lam b τ = n / 2 * Real.log τ - n / 2 * Real.log (2 * Real.pi) -
      (∑ i, Real.log (lam * d i + 1)) / 2 -
        τ / 2 * ∑ i, (yt i - (Xt *ᵥ b) i) ^ 2 / (lam * d i + 1) := by
  rw [rotatedLogLik, Real.log_div hτ.ne' (by positivity)]
  ring

/-- For $N, r > 0$, $\frac N2 \log\tau - \frac\tau2 r$ over $\tau > 0$ is largest at
$\tau = N/r$, and only there. -/
private theorem log_sub_le {N r τ : ℝ} (hN : 0 < N) (hr : 0 < r) (hτ : 0 < τ) :
    N / 2 * Real.log τ - τ / 2 * r ≤ N / 2 * Real.log (N / r) - N / r / 2 * r ∧
      (N / 2 * Real.log τ - τ / 2 * r = N / 2 * Real.log (N / r) - N / r / 2 * r ↔ τ = N / r) := by
  have hx : 0 < τ * r / N := by positivity
  have hlog : Real.log (τ * r / N) = Real.log τ + Real.log r - Real.log N := by
    rw [Real.log_div (by positivity) hN.ne', Real.log_mul hτ.ne' hr.ne']
  have hNr : Real.log (N / r) = Real.log N - Real.log r := Real.log_div hN.ne' hr.ne'
  have hc : N / r / 2 * r = N / 2 := by field_simp
  have key : N / 2 * Real.log τ - τ / 2 * r - (N / 2 * Real.log (N / r) - N / r / 2 * r) =
      N / 2 * (Real.log (τ * r / N) - (τ * r / N - 1)) := by
    rw [hlog, hNr, hc]
    field_simp
    ring
  constructor
  · have := Real.log_le_sub_one_of_pos hx
    nlinarith
  · constructor
    · intro h
      by_contra hne
      have hx1 : τ * r / N ≠ 1 := by
        intro h1
        apply hne
        field_simp at h1 ⊢
        linarith
      have := Real.log_lt_sub_one_of_pos hx hx1
      nlinarith
    · rintro rfl
      rfl

/-- **For a fixed variance ratio, weighted least squares and the mean squared residual maximize.**
Let $K$ be a real positive semidefinite $n \times n$ matrix with $K = U \operatorname{diag}(d)
U^\top$ for a real $n \times n$ matrix $U$ with $U^\top U = I_n$ and $d \in \mathbb{R}^n$, let
$\lambda \ge 0$, let $X$ be a real $n \times p$ matrix of full column rank (for instance $[W\ x]$)
and let $y \in \mathbb{R}^n$ be outside the column space of $X$. Put $\tilde y = U^\top y$,
$\tilde X = U^\top X$, $w_i = \lambda d_i + 1$ and $\Omega = \operatorname{diag}(w_i^{-1})$, let
$\hat b = (\tilde X^\top \Omega \tilde X)^{-1} \tilde X^\top \Omega \tilde y$ be the weighted
least-squares estimate with weights $w_i^{-1}$, and
$\mathrm{RSS}_w = \sum_i (\tilde y_i - (\tilde X \hat b)_i)^2 / w_i$ its weighted residual sum of
squares. Then:

* $\mathrm{RSS}_w > 0$;
* $\hat b$ is the generalized least-squares estimate $(X^\top V^{-1} X)^{-1} X^\top V^{-1} y$ of
  every linear mixed model with relatedness matrix $K$ and covariance $V = \sigma_g^2 K +
  \sigma_e^2 I_n$, where $\sigma_e^2 > 0$ and $\sigma_g^2 = \lambda \sigma_e^2$;
* for all $b \in \mathbb{R}^p$ and $\tau > 0$, the rotated log-likelihood
  $\ell(\lambda, b, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_i \log w_i -
  \frac\tau2 \sum_i (\tilde y_i - (\tilde X b)_i)^2 / w_i$ satisfies
  $\ell(\lambda, b, \tau) \le \ell(\lambda, \hat b, \hat\tau)$ with $\hat\tau = n / \mathrm{RSS}_w$,
  that is $\hat\tau^{-1} = \mathrm{RSS}_w / n$, and equality holds exactly when $b = \hat b$ and
  $\tau = \hat\tau$.

Source: derived here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient
mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824,
doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one
eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript
PMC3386377, the version read); its derivation, in their Online Methods, was not read. -/
theorem rotatedLogLik_le_wls {K U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hU : Uᵀ * U = 1)
    (hK : K = U * diagonal d * Uᵀ) (hpsd : K.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : Function.Injective X.mulVec) {y : Fin n → ℝ}
    (hy : y ∉ Set.range X.mulVec) {bhat : Fin p → ℝ}
    (hbhat : bhat = glsMatrix (Uᵀ * X) (diagonal fun i => lam * d i + 1) *ᵥ (Uᵀ *ᵥ y))
    {rss : ℝ} (hrss : rss = ∑ i, ((Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ bhat) i) ^ 2 / (lam * d i + 1)) :
    0 < rss ∧ (∀ M : Model n, M.K = K → M.σg2 = lam * M.σe2 → M.gls X y = bhat) ∧
      ∀ b τ, 0 < τ →
        rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b τ ≤
            rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam bhat (n / rss) ∧
          (rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b τ =
              rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam bhat (n / rss) ↔ b = bhat ∧ τ = n / rss) := by
  have hd := nonneg_of_posSemidef hU hK hpsd
  have hw : ∀ i, 0 < lam * d i + 1 := fun i => by nlinarith [hd i]
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hXt := injective_rotate hU hX
  have W := wls_le d hd hlam (Uᵀ *ᵥ y) hXt
  rw [← hbhat] at W
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd ⟨0, Subsingleton.elim _ _⟩ hy
    · exact h
  have hrss0 : 0 ≤ rss := hrss ▸ Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le
  have hrss_pos : 0 < rss := by
    refine lt_of_le_of_ne hrss0 fun h => hy ⟨bhat, ?_⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)).1 (hrss ▸ h.symm)
    have hres : Uᵀ *ᵥ y = (Uᵀ * X) *ᵥ bhat := funext fun i => by
      have := hz i (Finset.mem_univ _)
      rw [div_eq_zero_iff, sq_eq_zero_iff] at this
      rcases this with h1 | h1
      · linarith
      · exact absurd h1 (hw i).ne'
    have := congrArg (U *ᵥ ·) hres
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, hU'] using this.symm
  refine ⟨hrss_pos, fun M hMK hMg => ?_, fun b τ hτ => ?_⟩
  · have hσ := M.σe2_pos
    have hg : M.σg2 = lam / (1 / M.σe2) := by rw [hMg]; field_simp
    have he : M.σe2 = 1 / (1 / M.σe2) := by field_simp
    have hK' : M.K = U * diagonal d * Uᵀ := hMK.trans hK
    have hrot := fun b => logLik_eq_rotatedLogLik hU hK' (by positivity) hg he X y b
    have h1 := Model.logLik_le_logLik_gls (M := M) hX y bhat
    have h2 : M.logLik y (X *ᵥ M.gls X y) ≤ M.logLik y (X *ᵥ bhat) := by
      rw [hrot, hrot, rotatedLogLik_eq _ _ _ _ _ (by positivity),
        rotatedLogLik_eq _ _ _ _ _ (by positivity)]
      have := (W (M.gls X y)).1
      have hτ' : 0 < 1 / M.σe2 := by positivity
      nlinarith
    exact ((Model.logLik_eq_logLik_gls_iff (M := M) hX y bhat).1 (le_antisymm h1 h2)).symm
  · have hNr := log_sub_le (N := (n : ℝ)) (by exact_mod_cast hn) hrss_pos hτ
    have hQ := (W b).1
    rw [← hrss] at hQ
    rw [rotatedLogLik_eq _ _ _ _ _ hτ, rotatedLogLik_eq _ _ _ _ _ (by positivity), ← hrss]
    constructor
    · nlinarith [hNr.1]
    · constructor
      · intro h
        have hQb : ∑ i, ((Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ b) i) ^ 2 / (lam * d i + 1) = rss := by
          nlinarith [hNr.1]
        have hτeq : τ = n / rss := by
          refine hNr.2.1 ?_
          nlinarith [hNr.1]
        exact ⟨(W b).2.1 (hQb.trans hrss), hτeq⟩
      · rintro ⟨rfl, rfl⟩
        rw [← hrss]

/-- **A zero weighted residual sum of squares means an exact fit, and then no maximizer exists.**
Let $K$ be a real positive semidefinite $n \times n$ matrix with $K = U \operatorname{diag}(d)
U^\top$ for a real $n \times n$ matrix $U$ with $U^\top U = I_n$ and $d \in \mathbb{R}^n$, let
$X$ be a real $n \times p$ matrix of full column rank and $y \in \mathbb{R}^n$. Put
$\tilde y = U^\top y$, $\tilde X = U^\top X$ and, for each real $\lambda$,
$w_i(\lambda) = \lambda d_i + 1$, $\Omega_\lambda = \operatorname{diag}(w_i(\lambda)^{-1})$, the
weighted least-squares estimate
$\hat b(\lambda) = (\tilde X^\top \Omega_\lambda \tilde X)^{-1} \tilde X^\top \Omega_\lambda
\tilde y$ and
$\mathrm{RSS}_w(\lambda) = \sum_i (\tilde y_i - (\tilde X \hat b(\lambda))_i)^2 / w_i(\lambda)$.
Then:

* $\mathrm{RSS}_w(\lambda) = 0$ for some $\lambda \ge 0$ if and only if $y$ is in the column space
  of $X$;
* $\mathrm{RSS}_w(\lambda) = 0$ for every $\lambda \ge 0$ if and only if $y$ is in the column space
  of $X$;
* if $n \ge 1$ and $y = X b_0$, then for every $\lambda \ge 0$ the rotated log-likelihood
  $\ell(\lambda, b, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_i \log w_i(\lambda) -
  \frac\tau2 \sum_i (\tilde y_i - (\tilde X b)_i)^2 / w_i(\lambda)$ satisfies
  $\ell(\lambda, b_0, \tau) \to +\infty$ as $\tau \to +\infty$, and no $b \in \mathbb{R}^p$ and
  $\tau > 0$ maximize $\ell(\lambda, \cdot, \cdot)$ over $\mathbb{R}^p \times (0, \infty)$.

Source: derived here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient
mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824,
doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one
eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript
PMC3386377, the version read); its derivation, in their Online Methods, was not read. -/
theorem rss_eq_zero_iff_mem_range {K U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hK : K = U * diagonal d * Uᵀ) (hpsd : K.PosSemidef)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : Function.Injective X.mulVec) (y : Fin n → ℝ)
    {rss : ℝ → ℝ} (hrss : ∀ lam, rss lam = ∑ i, ((Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ
      (glsMatrix (Uᵀ * X) (diagonal fun i => lam * d i + 1) *ᵥ (Uᵀ *ᵥ y))) i) ^ 2 /
        (lam * d i + 1)) :
    ((∃ lam, 0 ≤ lam ∧ rss lam = 0) ↔ y ∈ Set.range X.mulVec) ∧
      ((∀ lam, 0 ≤ lam → rss lam = 0) ↔ y ∈ Set.range X.mulVec) ∧
      (0 < n → ∀ b₀, X *ᵥ b₀ = y → ∀ lam, 0 ≤ lam →
        Tendsto (fun τ => rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b₀ τ) atTop atTop ∧
          ¬ ∃ b τ, 0 < τ ∧ ∀ b' τ', 0 < τ' →
            rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b' τ' ≤
              rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b τ) := by
  have hd := nonneg_of_posSemidef hU hK hpsd
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hXt := injective_rotate hU hX
  have hfit : ∀ b₀, X *ᵥ b₀ = y → ∀ lam : ℝ,
      ∑ i, ((Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ b₀) i) ^ 2 / (lam * d i + 1) = 0 := by
    intro b₀ hb₀ lam
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hb₀, ← mulVec_mulVec, sub_self, zero_pow two_ne_zero, zero_div]
  have key : ∀ lam, 0 ≤ lam → (rss lam = 0 ↔ y ∈ Set.range X.mulVec) := by
    intro lam hlam
    have hw : ∀ i, 0 < lam * d i + 1 := fun i => by nlinarith [hd i]
    have hnn : ∀ b : Fin p → ℝ,
        0 ≤ ∑ i, ((Uᵀ *ᵥ y) i - ((Uᵀ * X) *ᵥ b) i) ^ 2 / (lam * d i + 1) :=
      fun b => Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le
    constructor
    · intro h
      set bhat := glsMatrix (Uᵀ * X) (diagonal fun i => lam * d i + 1) *ᵥ (Uᵀ *ᵥ y)
      refine ⟨bhat, ?_⟩
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)).1 ((hrss lam).symm.trans h)
      have hres : Uᵀ *ᵥ y = (Uᵀ * X) *ᵥ bhat := funext fun i => by
        have := hz i (Finset.mem_univ _)
        rw [div_eq_zero_iff, sq_eq_zero_iff] at this
        rcases this with h1 | h1
        · linarith
        · exact absurd h1 (hw i).ne'
      have := congrArg (U *ᵥ ·) hres
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, hU'] using this.symm
    · rintro ⟨b₀, hb₀⟩
      have W := (wls_le d hd hlam (Uᵀ *ᵥ y) hXt b₀).1
      rw [hfit b₀ hb₀] at W
      rw [hrss]
      exact le_antisymm W (hnn _)
  refine ⟨⟨fun ⟨lam, hlam, h⟩ => (key lam hlam).1 h, fun h => ⟨0, le_rfl, (key 0 le_rfl).2 h⟩⟩,
    ⟨fun h => (key 0 le_rfl).1 (h 0 le_rfl), fun h lam hlam => (key lam hlam).2 h⟩,
    fun hn b₀ hb₀ lam hlam => ?_⟩
  have hfun : (fun τ => rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b₀ τ) =
      fun τ => n / 2 * Real.log (τ / (2 * Real.pi)) - (∑ i, Real.log (lam * d i + 1)) / 2 := by
    funext τ
    rw [rotatedLogLik, hfit b₀ hb₀, mul_zero, sub_zero]
  have hT : Tendsto (fun τ => rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b₀ τ) atTop atTop := by
    rw [hfun]
    refine tendsto_atTop_add_const_right _ _ ?_
    refine Tendsto.const_mul_atTop (by positivity) ?_
    exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  refine ⟨hT, fun ⟨b, τ, hτ, hmax⟩ => ?_⟩
  obtain ⟨τ', hτ'1, hτ'2⟩ :=
    ((hT.eventually_gt_atTop (rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b τ)).and
      (eventually_gt_atTop 0)).exists
  exact absurd (hmax b₀ τ' hτ'2) (not_le.mpr hτ'1)

end Domains.Biology.StatisticalGenetics.EigenRotationLMM
