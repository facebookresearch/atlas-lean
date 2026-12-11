/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.Probability.Statistics.LinearModel.NestedF
public import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # MultiXcan: joint regression on principal components of predicted expression

MultiXcan tests one gene for association with a phenotype using the genetically predicted
expression of the gene in $p$ tissues at once. With the $n \times p$ matrix $T$ of predicted
expression (one column per tissue) and the phenotype $y \in \mathbb R^n$, it takes the
eigendecomposition $T^\top T = \sum_i \lambda_i v_i v_i^\top$, keeps the components with
$\lambda_{\max}/\lambda_i < 30$, regresses $y$ on the retained principal-component scores
$T v_i$ with an intercept, and compares the fit with the intercept-only model by an $F$ statistic.

## Main definitions

- `fStatistic`: the MultiXcan $F$ statistic.

## Main results

- `score_dotProduct`: the principal-component scores $s_i = T v_i$ are orthogonal, with
  $\|s_i\|^2 = \lambda_i$; the retained eigenvalues are positive; and the scores sum to $0$ when the
  columns of $T$ do.
- `rss_eq`: the two residual sums of squares and the $F$ statistic in closed form, when the
  columns of $T$ sum to $0$.
- `hasLaw_fStatistic`: when the columns of $T$ sum to $0$, $1 \le k$ and $k + 1 < n$, under the
  null hypothesis $y = a\mathbf 1 + \varepsilon$ with independent $N(0, \sigma^2)$ errors
  ($\sigma > 0$), the $F$ statistic has Snedecor's $F$ distribution with $k$ and $n - k - 1$ degrees
  of freedom.
- `marginalEstimate`: for nonzero columns $t_j$, the marginal estimates
  $\hat\gamma = D^{-1} T^\top y$, with $D = \mathrm{diag}(T^\top T)$, give
  $\hat g = (T^\top T)^{-1} T^\top y = (T^\top T)^{-1} D \hat\gamma$, which is the only
  least-squares estimate of the joint model $y = T g + e$ when $T^\top T$ is invertible; and
  $D = (n - 1) I_p$ for standardized columns.

## Notes

The undocumented helpers `eigval`, `eigvec`, `retained`, `score`, `design` and `interceptDesign`
are the pieces `fStatistic` is built from: the eigenvalues and a fixed orthonormal eigenbasis of
$T^\top T$, the retained components, the scores, and the designs of the two regressions. The
statistic is the nested-model statistic `nestedFStatistic` of these designs. When $Z^\top Z$ is
invertible, $\mathrm{RSS}(Z)$ is the least residual sum of squares of the regression of $y$ on the
columns of $Z$ (`Cslib.MachineLearning.LeastSquares.rssMinimizers_eq_singleton_of_injective`). The
covariance $\sigma_e^2 (T^\top T)^{-1}$ of $\hat g$, for invertible $T^\top T$ and uncorrelated
errors of variance $\sigma_e^2$ (Eq. (5) of the source), is `covariance_olsEstimator`. Not stated
here: the Bonferroni threshold over genes.

## References

- A. N. Barbeira, M. Pividori, J. Zheng et al., "Integrating predicted transcriptome from multiple
  tissues improves association detection", PLoS Genetics 15(1) (2019), e1007889, read in Europe
  PMC (PMC6358100): Results, "MultiXcan combines information across tissues using multivariate
  regression" (Eq. (1)), and Materials and Methods, "Definitions, notation and preliminaries",
  "MultiXcan" (Eq. (2)) and "Joint analysis estimation from marginal effects" (Eqs. (3)–(8)).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.MultiXcan

open Matrix Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LinearModel

variable {n p : ℕ}

-- `Tᵀ T` is symmetric.
theorem transpose_mul_self_isHermitian (T : Matrix (Fin n) (Fin p) ℝ) :
    (Tᵀ * T).IsHermitian := by
  simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self T

-- The eigenvalues `λ_i` of `Tᵀ T`.
@[nolint docBlame]
noncomputable def eigval (T : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) : ℝ :=
  (transpose_mul_self_isHermitian T).eigenvalues i

-- A fixed orthonormal basis of eigenvectors `v_i` of `Tᵀ T`, as vectors of `ℝ^p`.
@[nolint docBlame]
noncomputable def eigvec (T : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) : Fin p → ℝ :=
  ⇑((transpose_mul_self_isHermitian T).eigenvectorBasis i)

-- The retained components: `λ_j < 30 λ_i` for every `j`.
@[nolint docBlame]
noncomputable def retained (T : Matrix (Fin n) (Fin p) ℝ) : Finset (Fin p) :=
  {i | ∀ j, eigval T j < 30 * eigval T i}

-- The principal-component score `s_i = T v_i`.
@[nolint docBlame]
noncomputable def score (T : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) : Fin n → ℝ :=
  T *ᵥ eigvec T i

-- The design of the regression on an intercept and the retained scores: the column of ones, then
-- the score `s_i` of each retained component `i`.
@[nolint docBlame]
noncomputable def design (T : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Option (retained T)) ℝ :=
  fun m j => j.elim 1 fun i => score T i.1 m

-- The design of the intercept-only model: one column of ones.
@[nolint docBlame]
def interceptDesign : Matrix (Fin n) Unit ℝ := fun _ _ => 1

/-- **MultiXcan $F$ statistic on principal components of predicted expression.** Let $T$ be a real
$n \times p$ matrix, in MultiXcan the matrix whose column $t_j$ is the standardized predicted
expression of one gene in tissue $j$ for $n$ individuals, and let $y \in \mathbb R^n$ be the
phenotype. Let $\lambda_1, \dots, \lambda_p$ be the eigenvalues of $T^\top T$ and $v_1, \dots, v_p$
a fixed orthonormal basis of $\mathbb R^p$ of corresponding eigenvectors, with
$T^\top T = \sum_i \lambda_i v_i v_i^\top$. Component $i$ is retained when $\lambda_j < 30\lambda_i$
for every $j$, that is, when $\lambda_i > 0$ and $\lambda_{\max}/\lambda_i < 30$, with
$\lambda_{\max}$ the largest eigenvalue; let $R$ be the set of retained components, $k$ its size,
and $s_i = T v_i$ the principal-component score of component $i$. Let $X$ be the $n \times (k + 1)$
design whose columns are the vector $\mathbf 1$ of ones and the scores $s_i$, $i \in R$, and
$X_0 = \mathbf 1$ the $n \times 1$ design of the intercept-only model. For a design $Z$, let
$\mathrm{RSS}(Z) = \|y - Z\hat\beta_Z\|^2$, where $\hat\beta_Z = (Z^\top Z)^{-1} Z^\top y$, with
$(Z^\top Z)^{-1}$ read as $0$ when $Z^\top Z$ is singular. The MultiXcan $F$ statistic is

$$F = \frac{(\mathrm{RSS}(X_0) - \mathrm{RSS}(X))/k}{\mathrm{RSS}(X)/(n - k - 1)},$$

where $n - k - 1$ is read as $0$ when $n \le k + 1$ and a quotient by $0$ as $0$.

Source: A. N. Barbeira, M. Pividori, J. Zheng et al., "Integrating predicted transcriptome from
multiple tissues improves association detection", *PLoS Genetics* 15(1) (2019), e1007889,
Results, "MultiXcan combines information across tissues using multivariate regression" (Eq. (1),
the regression with an intercept on the principal components of the predicted expression, and an
$F$-test of its joint significance), and Materials and Methods, "MultiXcan" (Eq. (2) and the
condition-number threshold $30$ on the eigenvalues of $T^\top T$), stated there for standardized
predicted expression (and a centered phenotype in Eq. (2)). The degrees of freedom $k$ and
$n - k - 1$ and the conventions are made explicit here. -/
noncomputable def fStatistic (T : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : ℝ :=
  nestedFStatistic (design T) interceptDesign y

private theorem eigvec_dotProduct (T : Matrix (Fin n) (Fin p) ℝ) (i j : Fin p) :
    eigvec T i ⬝ᵥ eigvec T j = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (transpose_mul_self_isHermitian T).eigenvectorBasis.orthonormal
    j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [star_trivial] at h
  rw [eigvec, eigvec]
  refine h.trans ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

private theorem transpose_mulVec_score (T : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) :
    Tᵀ *ᵥ score T i = eigval T i • eigvec T i := by
  rw [score, mulVec_mulVec]
  exact (transpose_mul_self_isHermitian T).mulVec_eigenvectorBasis i

/-- **Orthogonality of the principal-component scores.** Let $T$ be a real $n \times p$ matrix, let
$\lambda_i$ and $v_i$ be the eigenvalues of $T^\top T$ and a fixed orthonormal basis of
corresponding eigenvectors, and let $s_i = T v_i$. Then:

- $s_i \cdot s_j = \lambda_i$ if $i = j$ and $s_i \cdot s_j = 0$ otherwise;
- every $i$ with $\lambda_j < 30\lambda_i$ for all $j$ (a retained component) has $\lambda_i > 0$;
- if every column of $T$ sums to $0$, then so does every $s_i$: $\sum_{m=1}^{n} s_{i,m} = 0$.

Source: A. N. Barbeira, M. Pividori, J. Zheng et al., "Integrating predicted transcriptome from
multiple tissues improves association detection", *PLoS Genetics* 15(1) (2019), e1007889,
Materials and Methods, "MultiXcan" (the principal components of the predicted expression),
stated there for standardized predicted expression. The statement is derived here. -/
theorem score_dotProduct (T : Matrix (Fin n) (Fin p) ℝ) :
    (∀ i j, score T i ⬝ᵥ score T j = if i = j then eigval T i else 0) ∧
      (∀ i ∈ retained T, 0 < eigval T i) ∧
      ((∀ l, ∑ m, T m l = 0) → ∀ i, ∑ m, score T i m = 0) := by
  refine ⟨fun i j => ?_, fun i hi => ?_, fun hT i => ?_⟩
  · rw [show score T j = T *ᵥ eigvec T j from rfl, dotProduct_mulVec, ← mulVec_transpose,
      transpose_mulVec_score, smul_dotProduct, eigvec_dotProduct]
    split_ifs <;> simp
  · have h := (Finset.mem_filter.1 hi).2 i
    linarith
  · simp only [score, mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hT]

private theorem sum_mul_score (T : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (b : Fin p → ℝ) (x : Fin n → ℝ) :
    ∑ m, x m * ∑ i ∈ S, b i * score T i m = ∑ i ∈ S, b i * (score T i ⬝ᵥ x) := by
  simp only [Finset.mul_sum, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  ring

private theorem sum_sq_score (T : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p))
    (b : Fin p → ℝ) :
    ∑ m, (∑ i ∈ S, b i * score T i m) ^ 2 = ∑ i ∈ S, b i ^ 2 * eigval T i := by
  have h := (score_dotProduct T).1
  have e1 : ∑ m, (∑ i ∈ S, b i * score T i m) ^ 2 =
      ∑ i ∈ S, ∑ k ∈ S, b i * b k * (score T i ⬝ᵥ score T k) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, dotProduct]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [e1]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [h, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq S i]
  simp only [hi, ite_true]
  ring

private theorem sum_sq_expand (T : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (S : Finset (Fin p)) (a : ℝ) (b : Fin p → ℝ) (hc : ∀ i ∈ S, ∑ m, score T i m = 0)
    (hl : ∀ i ∈ S, eigval T i ≠ 0) :
    ∑ m, (y m - a - ∑ i ∈ S, b i * score T i m) ^ 2 =
      (∑ m, (y m - (∑ m, y m) / n) ^ 2 - ∑ i ∈ S, (score T i ⬝ᵥ y) ^ 2 / eigval T i) +
        (n * (a - (∑ m, y m) / n) ^ 2 +
          ∑ i ∈ S, eigval T i * (b i - (score T i ⬝ᵥ y) / eigval T i) ^ 2) := by
  set ybar := (∑ m, y m) / n with hybar
  have h1 : ∑ m, ∑ i ∈ S, b i * score T i m = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i hi => by rw [← Finset.mul_sum, hc i hi, mul_zero]
  have h2 := sum_mul_score T S b y
  have h3 := sum_sq_score T S b
  have hL : ∑ m, (y m - a - ∑ i ∈ S, b i * score T i m) ^ 2 =
      ∑ m, y m ^ 2 - 2 * a * ∑ m, y m + n * a ^ 2 - 2 * ∑ i ∈ S, b i * (score T i ⬝ᵥ y) +
        ∑ i ∈ S, b i ^ 2 * eigval T i := by
    have e : ∀ m, (y m - a - ∑ i ∈ S, b i * score T i m) ^ 2 =
        y m ^ 2 - 2 * a * y m + a ^ 2 - 2 * (y m * ∑ i ∈ S, b i * score T i m) +
          2 * a * ∑ i ∈ S, b i * score T i m + (∑ i ∈ S, b i * score T i m) ^ 2 :=
      fun m => by ring
    rw [Finset.sum_congr rfl fun m _ => e m]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1, h2, h3]
    ring
  have hN : ∑ m, (y m - ybar) ^ 2 = ∑ m, y m ^ 2 - 2 * ybar * ∑ m, y m + n * ybar ^ 2 := by
    have e : ∀ m, (y m - ybar) ^ 2 = y m ^ 2 - 2 * ybar * y m + ybar ^ 2 := fun m => by ring
    rw [Finset.sum_congr rfl fun m _ => e m]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS : ∑ i ∈ S, eigval T i * (b i - (score T i ⬝ᵥ y) / eigval T i) ^ 2 -
      ∑ i ∈ S, (score T i ⬝ᵥ y) ^ 2 / eigval T i =
      ∑ i ∈ S, b i ^ 2 * eigval T i - 2 * ∑ i ∈ S, b i * (score T i ⬝ᵥ y) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hl i hi
    field_simp
    ring
  have hny : (n : ℝ) * ybar = ∑ m, y m := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · rw [hybar]
      field_simp
  rw [hL, hN]
  linear_combination (2 * a - 2 * ybar) * hny - hS


private theorem design_gram {T : Matrix (Fin n) (Fin p) ℝ} (hT : ∀ l, ∑ m, T m l = 0) :
    (design T)ᵀ * design T =
      diagonal (fun j : Option (retained T) => j.elim (n : ℝ) fun i => eigval T i.1) := by
  obtain ⟨hs, -, hc⟩ := score_dotProduct T
  ext j j'
  rcases j with _ | i <;> rcases j' with _ | i'
  · simp [design, Matrix.mul_apply]
  · simp [design, Matrix.mul_apply, hc hT i'.1]
  · simp [design, Matrix.mul_apply, hc hT i.1]
  · have h := hs i.1 i'.1
    simp only [dotProduct] at h
    simp only [design, transpose_apply, Matrix.mul_apply, Option.elim, diagonal_apply,
      Option.some.injEq, h]
    by_cases hii : i = i'
    · subst hii
      simp
    · simp [hii, Subtype.ext_iff.not.1 hii]

private theorem design_mulVec_olsEstimator {T : Matrix (Fin n) (Fin p) ℝ}
    (hT : ∀ l, ∑ m, T m l = 0) (hn : 0 < n) (y : Fin n → ℝ) :
    design T *ᵥ olsEstimator (design T) y = fun m =>
      (∑ m, y m) / n + ∑ i ∈ retained T, (score T i ⬝ᵥ y) / eigval T i * score T i m := by
  have hpos := (score_dotProduct T).2.1
  set d : Option (retained T) → ℝ := fun j => j.elim (n : ℝ) fun i => eigval T i.1 with hd
  have hd0 : ∀ j, d j ≠ 0 := by
    rintro (_ | i)
    · simpa [hd] using hn.ne'
    · exact (hpos i.1 i.2).ne'
  have hinv : ((design T)ᵀ * design T)⁻¹ = diagonal (fun j => (d j)⁻¹) := by
    rw [design_gram hT]
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (hd0 j)
  have hβ : olsEstimator (design T) y = fun j =>
      j.elim ((∑ m, y m) / n) fun i => (score T i.1 ⬝ᵥ y) / eigval T i.1 := by
    rw [olsEstimator, olsMatrix_eq, hinv, ← mulVec_mulVec]
    funext j
    rw [mulVec_diagonal]
    rcases j with _ | i
    · simp [hd, design, mulVec, dotProduct, div_eq_inv_mul]
    · simp [hd, design, mulVec, dotProduct, div_eq_inv_mul, mul_comm]
  rw [hβ]
  funext m
  simp only [mulVec, dotProduct, Fintype.sum_option, design, Option.elim, one_mul]
  congr 1
  rw [← Finset.sum_coe_sort (retained T)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem rssDesign_design {T : Matrix (Fin n) (Fin p) ℝ} (hT : ∀ l, ∑ m, T m l = 0)
    (y : Fin n → ℝ) :
    rssDesign (design T) y =
      ∑ m, (y m - (∑ m, y m) / n) ^ 2 - ∑ i ∈ retained T, (score T i ⬝ᵥ y) ^ 2 / eigval T i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rssDesign, dotProduct]
  have h := sum_sq_expand T y (retained T) ((∑ m, y m) / n)
    (fun i => (score T i ⬝ᵥ y) / eigval T i) (fun i _ => (score_dotProduct T).2.2 hT i)
    (fun i hi => ((score_dotProduct T).2.1 i hi).ne')
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, add_zero] at h
  rw [rssDesign, design_mulVec_olsEstimator hT hn y, ← h]
  simp only [dotProduct, Pi.sub_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private theorem rssDesign_intercept (y : Fin n → ℝ) :
    rssDesign (interceptDesign (n := n)) y = ∑ m, (y m - (∑ m, y m) / n) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rssDesign, dotProduct]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : ((interceptDesign (n := n))ᵀ * interceptDesign)⁻¹ =
      (Matrix.of fun _ _ => (n : ℝ)⁻¹ : Matrix Unit Unit ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    simp [interceptDesign, Matrix.mul_apply, hn']
  have hβ : interceptDesign *ᵥ olsEstimator interceptDesign y =
      fun _ : Fin n => (∑ m, y m) / n := by
    rw [olsEstimator, olsMatrix_eq, hinv]
    funext m
    simp [interceptDesign, mulVec, dotProduct, Matrix.mul_apply, div_eq_inv_mul, Finset.mul_sum]
  rw [rssDesign, hβ]
  simp [dotProduct, sq]

/-- **Closed form of the MultiXcan residual sums of squares.** Let $T$ be a real $n \times p$
matrix and $y \in \mathbb R^n$, with mean $\bar y = \frac1n \sum_m y_m$ (read as $0$ when
$n = 0$). As in the MultiXcan $F$ statistic, let $\lambda_i$ and $v_i$ be the eigenvalues and the
fixed orthonormal eigenvectors of $T^\top T$, $s_i = T v_i$, $R$ the set of components $i$ with
$\lambda_j < 30\lambda_i$ for every $j$, $k = |R|$, $X$ the design with the columns $\mathbf 1$ and
$s_i$ ($i \in R$), $X_0 = \mathbf 1$, $\mathrm{RSS}(Z) = \|y - Z (Z^\top Z)^{-1} Z^\top y\|^2$ (with
$(Z^\top Z)^{-1}$ read as $0$ when $Z^\top Z$ is singular), and
$F = \frac{(\mathrm{RSS}(X_0) - \mathrm{RSS}(X))/k}{\mathrm{RSS}(X)/(n - k - 1)}$, with $n - k - 1$
read as $0$ when $n \le k + 1$ and a quotient by $0$ as $0$. Then:

- $\mathrm{RSS}(X_0) = \sum_{m=1}^{n} (y_m - \bar y)^2$;
- if every column of $T$ sums to $0$, then
  $\mathrm{RSS}(X) = \mathrm{RSS}(X_0) - \sum_{i \in R} (s_i \cdot y)^2/\lambda_i$ and
  $F = \dfrac{\big(\sum_{i \in R} (s_i \cdot y)^2/\lambda_i\big)/k}{\mathrm{RSS}(X)/(n - k - 1)}$.

Source: A. N. Barbeira, M. Pividori, J. Zheng et al., "Integrating predicted transcriptome from
multiple tissues improves association detection", *PLoS Genetics* 15(1) (2019), e1007889,
Results, "MultiXcan combines information across tissues using multivariate regression" (Eq. (1),
the regression with an intercept and its $F$-test) and Materials and Methods, "MultiXcan" (the
retained principal components), stated there for standardized predicted expression (and a
centered phenotype in Eq. (2)). The closed forms are derived here. -/
theorem rss_eq (T : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    rssDesign (interceptDesign (n := n)) y = ∑ m, (y m - (∑ m, y m) / n) ^ 2 ∧
      ((∀ l, ∑ m, T m l = 0) →
        rssDesign (design T) y = rssDesign (interceptDesign (n := n)) y -
            ∑ i ∈ retained T, (score T i ⬝ᵥ y) ^ 2 / eigval T i ∧
          fStatistic T y =
            ((∑ i ∈ retained T, (score T i ⬝ᵥ y) ^ 2 / eigval T i) / (retained T).card) /
              (rssDesign (design T) y / ((n - (retained T).card - 1 : ℕ) : ℝ))) := by
  refine ⟨rssDesign_intercept y, fun hT => ?_⟩
  have hR : rssDesign (design T) y = rssDesign (interceptDesign (n := n)) y -
      ∑ i ∈ retained T, (score T i ⬝ᵥ y) ^ 2 / eigval T i := by
    rw [rssDesign_design hT, rssDesign_intercept]
  refine ⟨hR, ?_⟩
  rw [fStatistic, nestedFStatistic, show rssDesign (interceptDesign (n := n)) y -
    rssDesign (design T) y = ∑ i ∈ retained T, (score T i ⬝ᵥ y) ^ 2 / eigval T i by
      rw [hR]; ring]
  simp [Fintype.card_option, Nat.sub_sub, add_comm]

/-- **The MultiXcan $F$-test.** Let $T$ be a real $n \times p$ matrix whose columns sum to $0$. As
in the MultiXcan $F$ statistic, let $\lambda_i$ be the eigenvalues of $T^\top T$, $R$ the set of
retained components, those $i$ with $\lambda_j < 30\lambda_i$ for every $j$, and $k = |R|$, and
suppose $1 \le k$ and $k + 1 < n$. Let $(\Omega, \mu)$ be a probability space, $a \in \mathbb R$,
$\sigma > 0$, and $\varepsilon : \Omega \to \mathbb R^n$ such that $\sigma^{-1}\varepsilon$ has the
standard Gaussian law on $\mathbb R^n$, that is, independent standard normal coordinates. Under the
null hypothesis $y = a\mathbf 1 + \varepsilon$, in which the retained principal-component scores
have coefficient $0$, the MultiXcan $F$ statistic of $y$ has Snedecor's $F$ distribution with $k$
and $n - k - 1$ degrees of freedom.

Source: A. N. Barbeira, M. Pividori, J. Zheng et al., "Integrating predicted transcriptome from
multiple tissues improves association detection", *PLoS Genetics* 15(1) (2019), e1007889,
Results, "MultiXcan combines information across tissues using multivariate regression" (Eq. (1)
and an $F$-test of the joint significance of the regression), stated there for standardized
predicted expression. The null hypothesis, the Gaussian errors and the degrees of freedom are made
explicit here, and the law is derived here. -/
theorem hasLaw_fStatistic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Matrix (Fin n) (Fin p) ℝ} (hT : ∀ l, ∑ m, T m l = 0) (hk : 0 < (retained T).card)
    (hkn : (retained T).card + 1 < n) (a : ℝ) {ε : Ω → Fin n → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw (fun ω => σ⁻¹ • ε ω) (Measure.pi fun _ : Fin n => gaussianReal 0 1) μ) :
    HasLaw (fun ω => fStatistic T (fun m => a + ε ω m))
      (snedecorFMeasure (retained T).card (n - (retained T).card - 1)) μ := by
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos := (score_dotProduct T).2.1
  have hG : IsUnit ((design T)ᵀ * design T) := by
    rw [design_gram hT, isUnit_diagonal, Pi.isUnit_iff]
    rintro (_ | i)
    · exact isUnit_iff_ne_zero.2 hn'
    · exact isUnit_iff_ne_zero.2 (hpos i.1 i.2).ne'
  have hG₀ : IsUnit ((interceptDesign (n := n))ᵀ * interceptDesign) := by
    have h : (interceptDesign (n := n))ᵀ * interceptDesign = diagonal fun _ => (n : ℝ) := by
      ext i j
      simp [interceptDesign, Matrix.mul_apply, diagonal]
    rw [h, isUnit_diagonal, Pi.isUnit_iff]
    exact fun _ => isUnit_iff_ne_zero.2 hn'
  have hsub : LinearMap.range (toEuclideanLin (interceptDesign (n := n))) ≤
      LinearMap.range (toEuclideanLin (design T)) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨WithLp.toLp 2 (fun j => j.elim (WithLp.ofLp v ()) 0), ?_⟩
    simp only [toLpLin_apply]
    congr 1
    funext m
    simp [design, interceptDesign, mulVec, dotProduct, Fintype.sum_option]
  have hcard : Fintype.card (Option (retained T)) = (retained T).card + 1 := by simp
  have hβ : design T *ᵥ (fun j => j.elim a 0) = interceptDesign *ᵥ fun _ => a := by
    funext m
    simp [design, interceptDesign, mulVec, dotProduct, Fintype.sum_option]
  have h := hasLaw_nestedFStatistic hG hG₀ hsub (by rw [hcard, Fintype.card_unit]; omega)
    (by rw [hcard, Fintype.card_fin]; omega) (fun j => j.elim a 0) hβ hσ hε
  have hfun : (fun ω => nestedFStatistic (design T) interceptDesign
      (design T *ᵥ (fun j => j.elim a 0) + ε ω)) = fun ω => fStatistic T (fun m => a + ε ω m) := by
    funext ω
    rw [fStatistic]
    congr 1
    funext m
    simp [design, mulVec, dotProduct, Fintype.sum_option]
  rw [hfun, hcard, Fintype.card_unit, Fintype.card_fin, Nat.add_sub_cancel,
    show n - ((retained T).card + 1) = n - (retained T).card - 1 by omega] at h
  exact h

/-- **Joint estimates from marginal ones.** Let $T$ be a real $n \times p$ matrix with columns
$t_1, \dots, t_p$, let $y \in \mathbb R^n$, let $D = \mathrm{diag}(T^\top T)$, with entries
$D_{jj} = t_j \cdot t_j$, and let $\hat g = (T^\top T)^{-1} T^\top y$, with $(T^\top T)^{-1}$ read
as $0$ when $T^\top T$ is singular. Then:

- for every $j$ with $t_j \ne 0$, the marginal estimate
  $\hat\gamma_j = (t_j \cdot y)/(t_j \cdot t_j)$ minimizes $\sum_m (y_m - t_{j,m}\gamma)^2$ over
  $\gamma \in \mathbb R$: it is the slope of the marginal regression
  $y = t_j \gamma_j + \epsilon_j$;
- if $T^\top T$ is invertible, $\hat g$ is the only minimizer of $\sum_m (y_m - (T g)_m)^2$ over
  $g \in \mathbb R^p$: the least-squares estimate of the joint model $y = T g + e$;
- if every $t_j$ is nonzero, then $T^\top y = D\hat\gamma$ and
  $\hat g = (T^\top T)^{-1} D \hat\gamma$;
- if every column has $t_j \cdot t_j = n - 1$, as a column standardized to mean $0$ and sample
  standard deviation $1$ has, then $D = (n - 1) I_p$.

Source: A. N. Barbeira, M. Pividori, J. Zheng et al., "Integrating predicted transcriptome from
multiple tissues improves association detection", *PLoS Genetics* 15(1) (2019), e1007889,
Materials and Methods, "Joint analysis estimation from marginal effects", Eqs. (3), (4), (6) and
(8), which state that (4) and (6) solve the regressions (2) and (3), and the remark on
standardized $t_j$, stated there for a centered phenotype and standardized predicted expression.
The uniqueness of the joint minimizer for invertible $T^\top T$ and the statement for each nonzero
column are derived here. -/
theorem marginalEstimate (T : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    (∀ j, (Tᵀ * T) j j ≠ 0 → ∀ γ : ℝ,
      ∑ m, (y m - T m j * ((Tᵀ *ᵥ y) j / (Tᵀ * T) j j)) ^ 2 ≤ ∑ m, (y m - T m j * γ) ^ 2) ∧
      (IsUnit (Tᵀ * T).det →
        Cslib.MachineLearning.LeastSquares.rssMinimizers T y = {olsEstimator T y}) ∧
      ((∀ j, (Tᵀ * T) j j ≠ 0) →
        Tᵀ *ᵥ y = diagonal (fun j => (Tᵀ * T) j j) *ᵥ (fun j => (Tᵀ *ᵥ y) j / (Tᵀ * T) j j) ∧
          olsEstimator T y = (Tᵀ * T)⁻¹ *ᵥ
            (diagonal (fun j => (Tᵀ * T) j j) *ᵥ (fun j => (Tᵀ *ᵥ y) j / (Tᵀ * T) j j))) ∧
      ((∀ j, ∑ m, T m j ^ 2 = n - 1) →
        diagonal (fun j => (Tᵀ * T) j j) = ((n : ℝ) - 1) • 1) := by
  have hD : ∀ j, (Tᵀ * T) j j = ∑ m, T m j ^ 2 := fun j => by
    simp [Matrix.mul_apply, sq]
  have hTy : ∀ j, (Tᵀ *ᵥ y) j = ∑ m, T m j * y m := fun j => by
    simp [mulVec, dotProduct]
  have hdiag : (∀ j, (Tᵀ * T) j j ≠ 0) →
      Tᵀ *ᵥ y = diagonal (fun j => (Tᵀ * T) j j) *ᵥ (fun j => (Tᵀ *ᵥ y) j / (Tᵀ * T) j j) := by
    intro h
    funext j
    rw [mulVec_diagonal]
    field_simp [h j]
  have hmin : IsUnit (Tᵀ * T).det →
      Cslib.MachineLearning.LeastSquares.rssMinimizers T y = {olsEstimator T y} := by
    intro hdet
    have hinj : Function.Injective T.mulVec := by
      intro a b hab
      have h2 : (Tᵀ * T) *ᵥ a = (Tᵀ * T) *ᵥ b := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact congrArg (Tᵀ *ᵥ ·) hab
      exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet)) h2
    rw [Cslib.MachineLearning.LeastSquares.rssMinimizers_eq_singleton_of_injective T y hinj,
      olsEstimator, olsMatrix_eq]
  refine ⟨fun j hj γ => ?_, hmin, fun h => ⟨hdiag h, by
    rw [olsEstimator, olsMatrix_eq, ← mulVec_mulVec, ← hdiag h]⟩, fun h => ?_⟩
  · set d := (Tᵀ * T) j j
    set c := (Tᵀ *ᵥ y) j
    have hq : ∀ γ' : ℝ, ∑ m, (y m - T m j * γ') ^ 2 = ∑ m, y m ^ 2 - 2 * γ' * c + γ' ^ 2 * d := by
      intro γ'
      have e : ∀ m, (y m - T m j * γ') ^ 2 =
          y m ^ 2 - 2 * γ' * (T m j * y m) + γ' ^ 2 * T m j ^ 2 := fun m => by ring
      rw [Finset.sum_congr rfl fun m _ => e m]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD, hTy, d, c]
    have hd : 0 < d := by
      rw [show d = ∑ m, T m j ^ 2 from hD j] at hj ⊢
      exact lt_of_le_of_ne (Finset.sum_nonneg fun m _ => sq_nonneg _) (Ne.symm hj)
    rw [hq, hq]
    have key : ∑ m, y m ^ 2 - 2 * γ * c + γ ^ 2 * d -
        (∑ m, y m ^ 2 - 2 * (c / d) * c + (c / d) ^ 2 * d) = d * (γ - c / d) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg hd.le (sq_nonneg (γ - c / d))]
  · ext j l
    by_cases hjl : j = l
    · subst hjl
      simp [hD, h]
    · simp [diagonal, hjl]

end Domains.Biology.StatisticalGenetics.MultiXcan
