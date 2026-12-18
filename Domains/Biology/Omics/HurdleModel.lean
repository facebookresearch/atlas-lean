/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.LogisticSVM
public import Domains.Biology.Omics.CellularDetectionRate
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Two-part hurdle model for single-cell expression

For one gene measured in `n` cells, the two-part hurdle model splits each expression value `y i`
at the hurdle `0`: the value is detected when `0 < y i`. A logistic regression on the design rows
`X i` gives the detection probability `sigmoid (X i ⬝ᵥ βD)`, a Gaussian linear regression on the
same rows gives the law `N(X i ⬝ᵥ βC, v)` of a detected value, and the coefficient vectors `βD`,
`βC` and the variance `v` are separate parameters. The likelihood of one value is the detection
probability times the Gaussian density for a detected value, and one minus the detection
probability otherwise.

## Main definitions

* `hurdleLikelihood η μ v y`: the likelihood of one value `y`, with detection log-odds `η`, mean
  `μ` and variance `v`.
* `hurdleLogLikelihood X y βD βC v`: the log-likelihood of one gene, the sum over cells of the
  logarithms of those likelihoods, with `η = X i ⬝ᵥ βD` and `μ = X i ⬝ᵥ βC`.
* `detectionRateDesign W expr t hN`: a covariate matrix `W` with the cellular detection rate of
  the expression matrix `expr`, at threshold `t`, as one more column.

## Main results

* `hurdleLogLikelihood_eq_neg_logisticNLL_add`: for `v ≠ 0`, the log-likelihood is minus the
  logistic loss of the detection indicators over all cells plus the Gaussian log-likelihood of the
  detected cells.
* `isMaxOn_hurdleLogLikelihood_iff`: for `v ≠ 0`, `(βD, βC, v)` maximizes the log-likelihood over
  all coefficients and all nonzero variances exactly when `βD` minimizes the logistic loss and
  `(βC, v)` maximizes the Gaussian log-likelihood of the detected cells over nonzero variances.
* `gaussianReal_Iic_pos_and_lintegral_hurdleLikelihood_lt_one`: for `v ≠ 0`, the Gaussian part
  gives `(-∞, 0]` positive mass, and the likelihood of one value integrates to less than one
  against the unit mass at `0` plus Lebesgue measure on `[0, ∞)`.
* `restrict_Ioi_ne_smul_gaussianReal`: for `v ≠ 0`, no measure on `ℝ` restricts on `(0, ∞)` to the
  detection probability times the Gaussian part.

## Implementation notes

* Values `y ≤ 0` count as undetected, so the definitions take any real expression values; the
  source's values are nonnegative.
* The variance is a nonnegative real `v`, and the Gaussian density `gaussianPDFReal μ 0` is `0`, so
  a detected value has likelihood `0` when `v = 0`, and `Real.log 0 = 0`. The results assume
  `v ≠ 0`, as the source's variance is positive. The splitting of the log-likelihood fails at
  `v = 0`: for one cell with design entry `1`, value `1` and zero coefficients, the
  log-likelihood is `Real.log 0 = 0`, while the split form is `-Real.log 2`.

## References

* [G. Finak, A. McDavid, M. Yajima et al., *MAST: a flexible statistical framework for assessing
  transcriptional changes and characterizing heterogeneity in single-cell RNA sequencing data*
  (Methods, Single-cell RNA-seq hurdle model)][finak2015mast]
-/

@[expose] public section

namespace Domains.Biology.Omics.HurdleModel

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.LogisticSVM
open scoped NNReal ENNReal Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **Hurdle likelihood of one expression value.** For real numbers $\eta$ and $\mu$, a variance
$\sigma^2 \ge 0$ and an expression value $y \in \mathbb{R}$, the two-part hurdle model gives $y$
the likelihood

$$f(y) = \begin{cases} \Lambda(\eta)\, \varphi_{\mu, \sigma^2}(y) & \text{if } y > 0, \\
1 - \Lambda(\eta) & \text{if } y \le 0, \end{cases}$$

where $\Lambda(t) = 1/(1 + e^{-t})$ is the logistic function and
$\varphi_{\mu, \sigma^2}(y) = (2 \pi \sigma^2)^{-1/2} \exp\big(-(y - \mu)^2 / (2 \sigma^2)\big)$ is
the Gaussian density, read as $0$ when $\sigma^2 = 0$. The value is detected when $y > 0$:
$\Lambda(\eta)$ is the detection probability of the model, and $\varphi_{\mu, \sigma^2}$ is its
Gaussian working density for a detected value.

Source: introduced here, for the hurdle model of [G. Finak, A. McDavid, M. Yajima et al., *MAST:
a flexible statistical framework for assessing transcriptional changes and characterizing
heterogeneity in single-cell RNA sequencing data* (Methods, Single-cell RNA-seq hurdle
model)][finak2015mast], which is stated there through the logistic regression
$\operatorname{logit}(\Pr(Z_{ig} = 1)) = X_i \beta^D_g$ for the indicator $Z_{ig}$ of
$y_{ig} > 0$ and the Gaussian law $N(X_i \beta^C_g, \sigma_g^2)$ of $Y_{ig}$ given
$Z_{ig} = 1$, for normalized expression values $y_{ig}$ on the scale
$\log_2(\mathrm{TPM} + 1)$. -/
noncomputable def hurdleLikelihood (η μ : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  if 0 < y then Real.sigmoid η * gaussianPDFReal μ v y else 1 - Real.sigmoid η

/-- **Log-likelihood of the two-part hurdle model.** For $n$ cells, a real design matrix $X$ whose
row $X_i$ holds the covariates of cell $i$ (its columns indexed by a finite set), expression
values $y_1, \dots, y_n \in \mathbb{R}$ of one gene, discrete coefficients $\beta^D$, continuous
coefficients $\beta^C$ and a variance $\sigma^2 \ge 0$, the log-likelihood of the gene is

$$\ell(\beta^D, \beta^C, \sigma^2) = \sum_{i=1}^{n} \log f_i(y_i),$$

with the natural logarithm, read as $0$ at $0$, where
$f_i(y) = \Lambda(X_i \beta^D)\, \varphi_{X_i \beta^C, \sigma^2}(y)$ for $y > 0$ and
$f_i(y) = 1 - \Lambda(X_i \beta^D)$ for $y \le 0$. Here $\Lambda(t) = 1/(1 + e^{-t})$ is the
logistic function and
$\varphi_{\mu, \sigma^2}(y) = (2 \pi \sigma^2)^{-1/2} \exp\big(-(y - \mu)^2 / (2 \sigma^2)\big)$ is
the Gaussian density, read as $0$ when $\sigma^2 = 0$. Cell $i$ is detected when $y_i > 0$: a
logistic regression on the rows $X_i$ with coefficients $\beta^D$ gives its detection probability
$\Lambda(X_i \beta^D)$, over all cells, and a Gaussian linear working regression on the same
rows, with coefficients $\beta^C$ and variance $\sigma^2$, models its detected value.

Source: introduced here, for the hurdle model of [G. Finak, A. McDavid, M. Yajima et al., *MAST:
a flexible statistical framework for assessing transcriptional changes and characterizing
heterogeneity in single-cell RNA sequencing data* (Methods, Single-cell RNA-seq hurdle
model)][finak2015mast], which fits for each gene $g$ a logistic regression
$\operatorname{logit}(\Pr(Z_{ig} = 1)) = X_i \beta^D_g$ for the indicators $Z_{ig}$ of
$y_{ig} > 0$ and a Gaussian linear model $N(X_i \beta^C_g, \sigma_g^2)$ for the detected values,
on normalized expression values $y_{ig}$ on the scale $\log_2(\mathrm{TPM} + 1)$. -/
noncomputable def hurdleLogLikelihood (X : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) (βD βC : ι → ℝ)
    (v : ℝ≥0) : ℝ :=
  ∑ i, Real.log (hurdleLikelihood ((X *ᵥ βD) i) ((X *ᵥ βC) i) v (y i))

/-- **Hurdle design with a detection-rate column.** For $n$ cells, a real covariate matrix $W$
with row $W_i$ for cell $i$, a real expression matrix $(y_{ig})$ over $N > 0$ genes and a
threshold $t \ge 0$, this is the matrix $W$ with one more column, whose entry in row $i$ is the
cellular detection rate $\#\{g : y_{ig} > t\} / N$ of cell $i$.

Source: introduced here, for the design of [G. Finak, A. McDavid, M. Yajima et al., *MAST: a
flexible statistical framework for assessing transcriptional changes and characterizing
heterogeneity in single-cell RNA sequencing data* (Methods, Single-cell RNA-seq hurdle
model)][finak2015mast], which adds the cellular detection rate
$\mathrm{CDR}_i = \frac{1}{N} \sum_{g=1}^{N} z_{ig}$, with $z_{ig}$ the indicator of
$y_{ig} > 0$, as a column of the design matrix of both parts of the hurdle model. -/
noncomputable def detectionRateDesign {κ : Type*} {N : ℕ} (W : Matrix (Fin n) κ ℝ)
    (expr : Matrix (Fin n) (Fin N) ℝ) (threshold : ℝ≥0) (hN : 0 < N) :
    Matrix (Fin n) (κ ⊕ Fin 1) ℝ :=
  Matrix.fromCols W
    (Matrix.replicateCol (Fin 1) (CellularDetectionRate.cellularDetectionRate expr threshold hN))

/-- **The hurdle log-likelihood splits into a logistic and a Gaussian term.** For $n$ cells, a
real design matrix $X$ with rows $X_i$ (its columns indexed by a finite set), expression values
$y_1, \dots, y_n \in \mathbb{R}$ of one gene, coefficient vectors $\beta^D$ and $\beta^C$ and a
variance $\sigma^2 > 0$,

$$\ell(\beta^D, \beta^C, \sigma^2) = -L(\beta^D) + \sum_{i \,:\, y_i > 0}
\log \varphi_{X_i \beta^C, \sigma^2}(y_i).$$

Here $\ell(\beta^D, \beta^C, \sigma^2) = \sum_{i=1}^{n} \log f_i(y_i)$ is the log-likelihood of
the two-part hurdle model, with the natural logarithm,
$f_i(y) = \Lambda(X_i \beta^D)\, \varphi_{X_i \beta^C, \sigma^2}(y)$ for $y > 0$ and
$f_i(y) = 1 - \Lambda(X_i \beta^D)$ for $y \le 0$, $\Lambda(t) = 1/(1 + e^{-t})$ and
$\varphi_{\mu, \sigma^2}(y) = (2 \pi \sigma^2)^{-1/2} \exp\big(-(y - \mu)^2 / (2 \sigma^2)\big)$;
and $L(\beta) = \sum_{i=1}^{n} \big(\log(1 + e^{X_i \beta}) - z_i X_i \beta\big)$ is the logistic
loss, over all cells, of the detection indicators $z_i = 1$ if $y_i > 0$ and $z_i = 0$ otherwise.
The first term depends only on $\beta^D$, and the second, a sum over the detected cells, only on
$\beta^C$ and $\sigma^2$.

Source: derived here, for the hurdle model of [G. Finak, A. McDavid, M. Yajima et al., *MAST: a
flexible statistical framework for assessing transcriptional changes and characterizing
heterogeneity in single-cell RNA sequencing data* (Methods, Single-cell RNA-seq hurdle
model)][finak2015mast], which models the detection indicator and the level of a detected value
as conditionally independent and fits the logistic and the Gaussian part separately. -/
theorem hurdleLogLikelihood_eq_neg_logisticNLL_add (X : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ)
    (βD βC : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hurdleLogLikelihood X y βD βC v =
      -logisticNLL X (fun i ↦ if 0 < y i then 1 else 0) βD +
        ∑ i with 0 < y i, Real.log (gaussianPDFReal ((X *ᵥ βC) i) v (y i)) := by
  rw [logisticNLL_eq_neg_logLikelihood, neg_neg, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hσ := Real.sigmoid_pos ((X *ᵥ βD) i)
  by_cases hy : 0 < y i
  · simp only [hurdleLikelihood, hy, ↓reduceIte]
    rw [Real.log_mul hσ.ne' (gaussianPDFReal_pos _ _ _ hv).ne']
    ring
  · simp only [hurdleLikelihood, hy, ↓reduceIte]
    ring

/-- **The two parts of the hurdle model are estimated separately.** For $n$ cells, a real design
matrix $X$ with rows $X_i$ (its columns indexed by a finite set), expression values
$y_1, \dots, y_n \in \mathbb{R}$ of one gene, coefficient vectors $\beta^D$ and $\beta^C$ and a
variance $\sigma^2 > 0$, the triple $(\beta^D, \beta^C, \sigma^2)$ maximizes the log-likelihood
$\ell$ over all coefficient vectors and all variances $\tau^2 > 0$ if and only if $\beta^D$
minimizes the logistic loss $L$ over all coefficient vectors and $(\beta^C, \sigma^2)$ maximizes
the Gaussian log-likelihood of the detected cells,
$G(\gamma, \tau^2) = \sum_{i \,:\, y_i > 0} \log \varphi_{X_i \gamma, \tau^2}(y_i)$, over all
coefficient vectors $\gamma$ and all variances $\tau^2 > 0$.

Here $\ell(\beta^D, \beta^C, \sigma^2) = \sum_{i=1}^{n} \log f_i(y_i)$ is the log-likelihood of
the two-part hurdle model, with the natural logarithm,
$f_i(y) = \Lambda(X_i \beta^D)\, \varphi_{X_i \beta^C, \sigma^2}(y)$ for $y > 0$ and
$f_i(y) = 1 - \Lambda(X_i \beta^D)$ for $y \le 0$, $\Lambda(t) = 1/(1 + e^{-t})$ and
$\varphi_{\mu, \tau^2}(y) = (2 \pi \tau^2)^{-1/2} \exp\big(-(y - \mu)^2 / (2 \tau^2)\big)$;
and $L(\beta) = \sum_{i=1}^{n} \big(\log(1 + e^{X_i \beta}) - z_i X_i \beta\big)$ is the logistic
loss of the detection indicators $z_i = 1$ if $y_i > 0$ and $z_i = 0$ otherwise.

Source: derived here, for the hurdle model of [G. Finak, A. McDavid, M. Yajima et al., *MAST: a
flexible statistical framework for assessing transcriptional changes and characterizing
heterogeneity in single-cell RNA sequencing data* (Methods, Single-cell RNA-seq hurdle
model)][finak2015mast], which fits the logistic and the Gaussian part separately. -/
theorem isMaxOn_hurdleLogLikelihood_iff (X : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ)
    (βD βC : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsMaxOn (fun θ : (ι → ℝ) × (ι → ℝ) × ℝ≥0 ↦ hurdleLogLikelihood X y θ.1 θ.2.1 θ.2.2)
        {θ | θ.2.2 ≠ 0} (βD, βC, v) ↔
      IsMinOn (logisticNLL X (fun i ↦ if 0 < y i then 1 else 0)) Set.univ βD ∧
        IsMaxOn (fun q : (ι → ℝ) × ℝ≥0 ↦
            ∑ i with 0 < y i, Real.log (gaussianPDFReal ((X *ᵥ q.1) i) q.2 (y i)))
          {q | q.2 ≠ 0} (βC, v) := by
  simp only [isMaxOn_iff, isMinOn_iff, Set.mem_ofPred_eq, Set.mem_univ, forall_const,
    Prod.forall]
  constructor
  · intro h
    refine ⟨fun βD' ↦ ?_, fun βC' v' hv' ↦ ?_⟩
    · have key := h βD' βC v hv
      rw [hurdleLogLikelihood_eq_neg_logisticNLL_add X y _ _ hv,
        hurdleLogLikelihood_eq_neg_logisticNLL_add X y _ _ hv] at key
      linarith
    · have key := h βD βC' v' hv'
      rw [hurdleLogLikelihood_eq_neg_logisticNLL_add X y _ _ hv',
        hurdleLogLikelihood_eq_neg_logisticNLL_add X y _ _ hv] at key
      linarith
  · rintro ⟨hD, hC⟩ βD' βC' v' hv'
    rw [hurdleLogLikelihood_eq_neg_logisticNLL_add X y _ _ hv',
      hurdleLogLikelihood_eq_neg_logisticNLL_add X y _ _ hv]
    have h1 := hD βD'
    have h2 := hC βC' v' hv'
    linarith

/-- **The Gaussian part leaves the hurdle density unnormalized.** For real numbers $\eta$ and
$\mu$ and a variance $\sigma^2 > 0$, the Gaussian law $N(\mu, \sigma^2)$ gives the half-line
$(-\infty, 0]$ positive mass, and the hurdle likelihood $f$ of one expression value has total
mass less than one on $[0, \infty)$:

$$N(\mu, \sigma^2)\big((-\infty, 0]\big) > 0, \qquad
\int f \, d\big(\delta_0 + \lambda|_{[0, \infty)}\big) < 1.$$

Here $f(y) = \Lambda(\eta)\, \varphi_{\mu, \sigma^2}(y)$ for $y > 0$ and
$f(y) = 1 - \Lambda(\eta)$ for $y \le 0$, with the logistic function
$\Lambda(t) = 1/(1 + e^{-t})$ and the density $\varphi_{\mu, \sigma^2}$ of $N(\mu, \sigma^2)$;
$\delta_0$ is the unit mass at $0$, where an undetected value sits, and $\lambda|_{[0, \infty)}$
is Lebesgue measure on $[0, \infty)$.

Source: derived here, for the hurdle model of [G. Finak, A. McDavid, M. Yajima et al., *MAST: a
flexible statistical framework for assessing transcriptional changes and characterizing
heterogeneity in single-cell RNA sequencing data* (Methods, Single-cell RNA-seq hurdle
model)][finak2015mast], which models an expression value, given that it is detected, by the
Gaussian law $N(X_i \beta^C_g, \sigma_g^2)$. -/
theorem gaussianReal_Iic_pos_and_lintegral_hurdleLikelihood_lt_one (η μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    0 < gaussianReal μ v (Set.Iic 0) ∧
      ∫⁻ y, ENNReal.ofReal (hurdleLikelihood η μ v y)
          ∂(Measure.dirac 0 + volume.restrict (Set.Ici 0)) < 1 := by
  have hIic : 0 < gaussianReal μ v (Set.Iic 0) := by
    refine pos_iff_ne_zero.mpr fun h ↦ ?_
    have h0 := gaussianReal_absolutelyContinuous' μ hv h
    simp [Real.volume_Iic] at h0
  refine ⟨hIic, ?_⟩
  have hσ := Real.sigmoid_pos η
  have hσ1 := Real.sigmoid_lt_one η
  have hIoi : gaussianReal μ v (Set.Ioi 0) < 1 := by
    have hc := prob_compl_eq_one_sub (μ := gaussianReal μ v) (measurableSet_Iic (a := (0 : ℝ)))
    rw [Set.compl_Iic] at hc
    rw [hc]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hIic.ne'
  have hpos : ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (hurdleLikelihood η μ v y) =
      ENNReal.ofReal (Real.sigmoid η) * gaussianReal μ v (Set.Ioi 0) := by
    rw [gaussianReal_apply μ hv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    simp only [hurdleLikelihood, Set.mem_Ioi.mp hy, ↓reduceIte, gaussianPDF]
    rw [ENNReal.ofReal_mul hσ.le]
  rw [lintegral_add_measure, lintegral_dirac, ← restrict_Ioi_eq_restrict_Ici, hpos]
  simp only [hurdleLikelihood, lt_irrefl, ↓reduceIte]
  calc ENNReal.ofReal (1 - Real.sigmoid η) + ENNReal.ofReal (Real.sigmoid η) *
        gaussianReal μ v (Set.Ioi 0)
      < ENNReal.ofReal (1 - Real.sigmoid η) + ENNReal.ofReal (Real.sigmoid η) * 1 := by
        gcongr
        all_goals exact ENNReal.ofReal_ne_top
    _ = 1 := by
        rw [mul_one, ← ENNReal.ofReal_add (by linarith) hσ.le]
        simp

/-- **No law of an expression value has the Gaussian part as its detected part.** For real
numbers $\eta$ and $\mu$, a variance $\sigma^2 > 0$ and every measure $P$ on $\mathbb{R}$, the
restriction of $P$ to the detected range $(0, \infty)$ is not $\Lambda(\eta)\, N(\mu, \sigma^2)$,
where $\Lambda(t) = 1/(1 + e^{-t})$ is the logistic function and $N(\mu, \sigma^2)$ is the
Gaussian law with mean $\mu$ and variance $\sigma^2$: no $P$ satisfies
$P(A \cap (0, \infty)) = \Lambda(\eta)\, N(\mu, \sigma^2)(A)$ for every Borel set
$A \subseteq \mathbb{R}$.

Source: derived here, for the hurdle model of [G. Finak, A. McDavid, M. Yajima et al., *MAST: a
flexible statistical framework for assessing transcriptional changes and characterizing
heterogeneity in single-cell RNA sequencing data* (Methods, Single-cell RNA-seq hurdle
model)][finak2015mast], which gives a value of gene $g$ in cell $i$ the detection probability
$\Lambda(X_i \beta^D_g)$ and, given that it is detected, the Gaussian law
$N(X_i \beta^C_g, \sigma_g^2)$. -/
theorem restrict_Ioi_ne_smul_gaussianReal (η μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (P : Measure ℝ) :
    P.restrict (Set.Ioi 0) ≠ ENNReal.ofReal (Real.sigmoid η) • gaussianReal μ v := by
  intro h
  have h1 := congrArg (fun m : Measure ℝ ↦ m (Set.Iic 0)) h
  simp only [Measure.restrict_apply measurableSet_Iic, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at h1
  rw [Set.Iic_inter_Ioi, Set.Ioc_self, measure_empty] at h1
  have hIic := (gaussianReal_Iic_pos_and_lintegral_hurdleLikelihood_lt_one η μ hv).1
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.sigmoid_pos η)).ne' hIic.ne' h1.symm

end Domains.Biology.Omics.HurdleModel
