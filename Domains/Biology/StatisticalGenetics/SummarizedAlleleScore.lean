/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Probability.Moments.Covariance

/-!
# Summarized-data allele score estimator

In a one-sample Mendelian randomization analysis, genetic variants $G_k$, for $k$ in a finite set,
are instruments for a risk factor $X$ and an outcome $Y$, and an allele score $Z = \sum_k w_k G_k$
with weights $w_k$ specified in advance is used as a single instrument. Burgess, Dudbridge and
Thompson compute its instrumental-variable estimate from summarized data: the estimates
$\hat\beta_{Xk}$ and $\hat\beta_{Yk}$ of the associations of each variant with $X$ and with $Y$,
and the standard errors $\sigma_{Yk}$ of the $\hat\beta_{Yk}$. This module defines their
summarized-data allele score estimator, proves the exact covariance identity behind it, its
exactness when the variances of the variants are proportional to $\sigma_{Yk}^{-2}$, its
leading-order variance, its reduction to the inverse-variance weighted estimator `ivw` of
`Domains.Biology.StatisticalGenetics.MendelianRandomization` and its form for equal weights.

## Main definitions

* `alleleScoreEstimate w bX bY seY`: the estimate
  $\hat\beta_{SSw} = \sum_k w_k \hat\beta_{Yk} \sigma_{Yk}^{-2} / \sum_k w_k \hat\beta_{Xk}
  \sigma_{Yk}^{-2}$, which is $0$ when the denominator is $0$.

## Main results

* `covariance_div_covariance_score`: for real square-integrable $X$, $Y$ and $G_k$ under a finite
  measure, with $\operatorname{var}(G_k) \ne 0$ and $\hat\beta_{Xk}$, $\hat\beta_{Yk}$ the ratios
  $\operatorname{cov}(X, G_k) / \operatorname{var}(G_k)$ and
  $\operatorname{cov}(Y, G_k) / \operatorname{var}(G_k)$, the ratio
  $\operatorname{cov}(Y, Z) / \operatorname{cov}(X, Z)$ equals
  $\sum_k w_k \hat\beta_{Yk} \operatorname{var}(G_k) / \sum_k w_k \hat\beta_{Xk}
  \operatorname{var}(G_k)$, with no assumption on the correlation of the variants.
* `covariance_div_covariance_score_eq_alleleScoreEstimate`: under the same hypotheses, if
  $\operatorname{var}(G_k) = c\,\sigma_{Yk}^{-2}$ for a real $c \ne 0$ and nonzero real
  $\sigma_{Yk}$, the ratio $\operatorname{cov}(Y, Z) / \operatorname{cov}(X, Z)$ is
  $\hat\beta_{SSw}$.
* `variance_alleleScoreEstimate`: with the $\hat\beta_{Xk}$ fixed and the $\hat\beta_{Yk}$ real
  square-integrable random variables on a probability space, pairwise uncorrelated, with variances
  $\sigma_{Yk}^2$, the variance of $\hat\beta_{SSw}$ is
  $\sum_k w_k^2 \sigma_{Yk}^{-2} / (\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2})^2$, and its
  standard deviation is
  $(\sum_k w_k^2 \sigma_{Yk}^{-2})^{1/2} / |\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2}|$.
* `alleleScoreEstimate_self`: with the weights $w_k = \hat\beta_{Xk}$, $\hat\beta_{SSw}$ is the
  inverse-variance weighted estimate, and the standard deviation above is
  $(\sum_k \hat\beta_{Xk}^2 \sigma_{Yk}^{-2})^{-1/2}$.
* `alleleScoreEstimate_one_of_inv_sq_eq`: with equal weights and
  $\sigma_{Xk}^{-2} = c\,\sigma_{Yk}^{-2}$ for a real $c \ne 0$, $\hat\beta_{SSw}$ is the ratio of
  the inverse-variance weighted means of the $\hat\beta_{Yk}$, with weights $\sigma_{Yk}^{-2}$, and
  of the $\hat\beta_{Xk}$, with weights $\sigma_{Xk}^{-2}$.

## Implementation notes

The weights, the associations and the standard errors are real numbers; the standard errors are
fixed, as in the source, which treats them as known. A quotient by $0$ is $0$, so a variant with
$\sigma_{Yk} = 0$ adds $0$ to both sums of $\hat\beta_{SSw}$, and $\hat\beta_{SSw}$ is $0$ when its
denominator is $0$. Under this convention `variance_alleleScoreEstimate` and
`alleleScoreEstimate_self` need no condition on the standard errors or on the denominator, and
`alleleScoreEstimate_one_of_inv_sq_eq` needs only its proportionality constant to be nonzero.

The covariance identity is stated for a finite measure $\mu$, with
$\operatorname{cov}(U, V) = \int (U - \int U\,d\mu)(V - \int V\,d\mu)\,d\mu$ and
$\operatorname{var}(U) = \operatorname{cov}(U, U)$. For the empirical distribution of a sample of
$n$ individuals, a probability measure, these are the sample covariance and variance with divisor
$n$; the divisor $n - 1$ multiplies every covariance and variance by $n / (n - 1)$, which leaves
each ratio unchanged.

The source passes from the covariance identity to $\hat\beta_{SSw}$ because
$\operatorname{var}(G_k)$ is approximately proportional to $\sigma_{Yk}^{-2}$ when the variants
explain a small proportion of the variance of the outcome, and calls the estimate with equal
weights equivalent to the ratio of two inverse-variance weighted meta-analyses because the
$\sigma_{Xk}^{-2}$ are approximately proportional to the $\sigma_{Yk}^{-2}$. These approximations
are not formalized: `covariance_div_covariance_score_eq_alleleScoreEstimate` and
`alleleScoreEstimate_one_of_inv_sq_eq` state the identities under exact proportionality. The
source's delta-method standard error, its equation (3), has two further terms, for the variability
of the denominator of $\hat\beta_{SSw}$ and its correlation with the numerator, and the first
term dominates when the associations with the risk factor are precisely estimated;
`variance_alleleScoreEstimate` computes the variance with the $\hat\beta_{Xk}$ fixed, whose square
root is that first term.

## References

* S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple instrumental
  variables in Mendelian randomization: comparison of allele score and summarized data methods",
  Statistics in Medicine 35(11) (2016), 1880–1906, doi:10.1002/sim.6835: Section 3.2 (equations
  (1)–(3)) and Section 3.3 (equations (4) and (5)).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.StatisticalGenetics.SummarizedAlleleScore

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ivw ivwWeight weightedMean)

variable {ι : Type*} [Fintype ι]

/-- **Summarized-data allele score estimator.** Let $\iota$ be a finite set of genetic variants,
used as instruments for a risk factor $X$ and an outcome $Y$. For each variant $k$ let
$\hat\beta_{Xk}$ and $\hat\beta_{Yk}$ be real estimates of its associations with $X$ and with
$Y$, let $\sigma_{Yk}$ be the real standard error of $\hat\beta_{Yk}$, and let $w_k$ be a real
weight specified in advance. The summarized-data allele score estimate is

$$\hat\beta_{SSw} = \frac{\sum_k w_k \hat\beta_{Yk} \sigma_{Yk}^{-2}}{\sum_k w_k \hat\beta_{Xk}
\sigma_{Yk}^{-2}}.$$

Here a quotient by $0$ is $0$: a variant with $\sigma_{Yk} = 0$ adds $0$ to both sums, and the
estimate is $0$ when the denominator is $0$.

Source: S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple
instrumental variables in Mendelian randomization: comparison of allele score and summarized data
methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, equation (2), with the
standard errors treated as known. -/
noncomputable def alleleScoreEstimate (w bX bY seY : ι → ℝ) : ℝ :=
  (∑ k, w k * bY k / seY k ^ 2) / ∑ k, w k * bX k / seY k ^ 2

section Covariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The covariance with a weighted sum is the weighted sum of the covariances. -/
private theorem covariance_score {U : Ω → ℝ} {G : ι → Ω → ℝ} (hU : MemLp U 2 μ)
    (hG : ∀ k, MemLp (G k) 2 μ) (w : ι → ℝ) :
    cov[U, fun ω => ∑ k, w k * G k ω; μ] = ∑ k, w k * cov[U, G k; μ] := by
  rw [covariance_fun_sum_right (X := fun k ω => w k * G k ω) (fun k => (hG k).const_mul (w k))
    hU]
  exact Finset.sum_congr rfl fun k _ => covariance_const_mul_right (w k)

/-- **The instrumental-variable estimate of an allele score from per-variant associations.** Let
$\mu$ be a finite measure, for instance the empirical distribution of a sample, and let $X$ (a
risk factor), $Y$ (an outcome) and $G_k$, for $k$ in a finite set $\iota$ (genetic variants), be
real square-integrable functions. Write
$\operatorname{cov}(U, V) = \int (U - \int U\,d\mu)(V - \int V\,d\mu)\,d\mu$ and
$\operatorname{var}(U) = \operatorname{cov}(U, U)$, the covariance and the variance when $\mu$ is a
probability measure. Suppose $\operatorname{var}(G_k) \ne 0$ for every $k$, and let
$\hat\beta_{Xk} = \operatorname{cov}(X, G_k) / \operatorname{var}(G_k)$ and
$\hat\beta_{Yk} = \operatorname{cov}(Y, G_k) / \operatorname{var}(G_k)$. Then for real weights
$w_k$ and the allele score $Z = \sum_k w_k G_k$, whether or not the $G_k$ are correlated,

$$\frac{\operatorname{cov}(Y, Z)}{\operatorname{cov}(X, Z)} = \frac{\sum_k w_k \hat\beta_{Yk}
\operatorname{var}(G_k)}{\sum_k w_k \hat\beta_{Xk} \operatorname{var}(G_k)},$$

where a quotient by $0$ is $0$.

Source: S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple
instrumental variables in Mendelian randomization: comparison of allele score and summarized data
methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, equation (1), for the
sample covariances and variances of one dataset, with the remark that the calculation does not
use that the variants are uncorrelated. -/
theorem covariance_div_covariance_score {X Y : Ω → ℝ} {G : ι → Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hG : ∀ k, MemLp (G k) 2 μ) (hG0 : ∀ k, Var[G k; μ] ≠ 0)
    {bX bY : ι → ℝ} (hbX : ∀ k, bX k = cov[X, G k; μ] / Var[G k; μ])
    (hbY : ∀ k, bY k = cov[Y, G k; μ] / Var[G k; μ]) (w : ι → ℝ) :
    cov[Y, fun ω => ∑ k, w k * G k ω; μ] / cov[X, fun ω => ∑ k, w k * G k ω; μ] =
      (∑ k, w k * bY k * Var[G k; μ]) / ∑ k, w k * bX k * Var[G k; μ] := by
  rw [covariance_score hY hG, covariance_score hX hG]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [hbY, mul_assoc, div_mul_cancel₀ _ (hG0 k)]
  · rw [hbX, mul_assoc, div_mul_cancel₀ _ (hG0 k)]

/-- **Exactness of the summarized-data estimate under proportional variances.** Let $\mu$ be a
finite measure, for instance the empirical distribution of a sample, and let $X$ (a risk factor),
$Y$ (an outcome) and $G_k$, for $k$ in a finite set $\iota$ (genetic variants), be real
square-integrable functions. Write
$\operatorname{cov}(U, V) = \int (U - \int U\,d\mu)(V - \int V\,d\mu)\,d\mu$ and
$\operatorname{var}(U) = \operatorname{cov}(U, U)$. Let $\sigma_{Yk}$ be nonzero real numbers and
suppose that $\operatorname{var}(G_k) = c\,\sigma_{Yk}^{-2}$ for every $k$, for a real $c \ne 0$.
Let $\hat\beta_{Xk} = \operatorname{cov}(X, G_k) / \operatorname{var}(G_k)$ and
$\hat\beta_{Yk} = \operatorname{cov}(Y, G_k) / \operatorname{var}(G_k)$. Then for real weights
$w_k$ and the allele score $Z = \sum_k w_k G_k$, whether or not the $G_k$ are correlated,

$$\frac{\operatorname{cov}(Y, Z)}{\operatorname{cov}(X, Z)} = \frac{\sum_k w_k \hat\beta_{Yk}
\sigma_{Yk}^{-2}}{\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2}},$$

the summarized-data allele score estimate, where a quotient by $0$ is $0$.

Source: derived here, for S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on
multiple instrumental variables in Mendelian randomization: comparison of allele score and
summarized data methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, where the
passage from equation (1) to equation (2) uses that $\operatorname{var}(G_k)$ is approximately
proportional to $\sigma_{Yk}^{-2}$ when the variants explain a small proportion of the variance of
the outcome. -/
theorem covariance_div_covariance_score_eq_alleleScoreEstimate {X Y : Ω → ℝ} {G : ι → Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hG : ∀ k, MemLp (G k) 2 μ) {seY : ι → ℝ}
    (hse : ∀ k, seY k ≠ 0) {c : ℝ} (hc : c ≠ 0) (hvar : ∀ k, Var[G k; μ] = c / seY k ^ 2)
    {bX bY : ι → ℝ} (hbX : ∀ k, bX k = cov[X, G k; μ] / Var[G k; μ])
    (hbY : ∀ k, bY k = cov[Y, G k; μ] / Var[G k; μ]) (w : ι → ℝ) :
    cov[Y, fun ω => ∑ k, w k * G k ω; μ] / cov[X, fun ω => ∑ k, w k * G k ω; μ] =
      alleleScoreEstimate w bX bY seY := by
  have hG0 : ∀ k, Var[G k; μ] ≠ 0 := fun k => by
    rw [hvar]
    exact div_ne_zero hc (pow_ne_zero 2 (hse k))
  have h : ∀ b : ι → ℝ, ∑ k, w k * b k * Var[G k; μ] = c * ∑ k, w k * b k / seY k ^ 2 := by
    intro b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hvar]; ring
  rw [covariance_div_covariance_score hX hY hG hG0 hbX hbY, alleleScoreEstimate, h, h,
    mul_div_mul_left _ _ hc]

end Covariance

/-- The estimate as a linear combination of the outcome associations. -/
private theorem alleleScoreEstimate_eq_sum (w bX bY seY : ι → ℝ) :
    alleleScoreEstimate w bX bY seY =
      ∑ k, w k / seY k ^ 2 / (∑ j, w j * bX j / seY j ^ 2) * bY k := by
  unfold alleleScoreEstimate
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Leading-order variance of the summarized-data allele score estimate.** Let $\iota$ be a
finite set of genetic variants, with real weights $w_k$, real associations $\hat\beta_{Xk}$ with
the risk factor, treated as fixed, and real standard errors $\sigma_{Yk}$. Let the associations
$\hat\beta_{Yk}$ with the outcome be real square-integrable random variables on a probability
space that are pairwise uncorrelated, with $\operatorname{var}(\hat\beta_{Yk}) = \sigma_{Yk}^2$.
Then the summarized-data allele score estimate
$\hat\beta_{SSw} = \sum_k w_k \hat\beta_{Yk} \sigma_{Yk}^{-2} / \sum_k w_k \hat\beta_{Xk}
\sigma_{Yk}^{-2}$ has variance

$$\operatorname{var}(\hat\beta_{SSw}) = \frac{\sum_k w_k^2 \sigma_{Yk}^{-2}}{\bigl(\sum_k w_k
\hat\beta_{Xk} \sigma_{Yk}^{-2}\bigr)^2}$$

and standard deviation $\bigl(\sum_k w_k^2 \sigma_{Yk}^{-2}\bigr)^{1/2} / \bigl|\sum_k w_k
\hat\beta_{Xk} \sigma_{Yk}^{-2}\bigr|$. Here a quotient by $0$ is $0$: a variant with
$\sigma_{Yk} = 0$ adds $0$ to every sum, and both sides are $0$ when
$\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2} = 0$.

Source: the first term of the delta-method standard error of S. Burgess, F. Dudbridge and S. G.
Thompson, "Combining information on multiple instrumental variables in Mendelian randomization:
comparison of allele score and summarized data methods", Statistics in Medicine 35(11) (2016),
1880–1906, Section 3.2, equation (3), stated for uncorrelated variants. The variance with the
$\hat\beta_{Xk}$ fixed is derived here. -/
theorem variance_alleleScoreEstimate {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (w bX seY : ι → ℝ) {bY : ι → Ω → ℝ} (hL2 : ∀ k, MemLp (bY k) 2 μ)
    (hcov : ∀ i j, i ≠ j → cov[bY i, bY j; μ] = 0) (hvar : ∀ k, Var[bY k; μ] = seY k ^ 2) :
    Var[fun ω => alleleScoreEstimate w bX (fun k => bY k ω) seY; μ] =
        (∑ k, w k ^ 2 / seY k ^ 2) / (∑ k, w k * bX k / seY k ^ 2) ^ 2 ∧
      Real.sqrt (Var[fun ω => alleleScoreEstimate w bX (fun k => bY k ω) seY; μ]) =
        Real.sqrt (∑ k, w k ^ 2 / seY k ^ 2) / |∑ k, w k * bX k / seY k ^ 2| := by
  classical
  set D := ∑ k, w k * bX k / seY k ^ 2 with hD
  set a : ι → ℝ := fun k => w k / seY k ^ 2 / D with ha
  have hV : Var[fun ω => alleleScoreEstimate w bX (fun k => bY k ω) seY; μ] =
      (∑ k, w k ^ 2 / seY k ^ 2) / D ^ 2 := by
    simp_rw [alleleScoreEstimate_eq_sum]
    change Var[fun ω => ∑ k, a k * bY k ω; μ] = _
    have hL2a : ∀ k, MemLp (fun ω => a k * bY k ω) 2 μ := fun k => (hL2 k).const_mul _
    rw [variance_fun_sum hL2a]
    have hdiag : ∀ i j, cov[fun ω => a i * bY i ω, fun ω => a j * bY j ω; μ] =
        if i = j then a j ^ 2 * seY j ^ 2 else 0 := by
      intro i j
      rw [covariance_const_mul_left, covariance_const_mul_right]
      split_ifs with h
      · subst h
        rw [covariance_self (hL2 i).aemeasurable, hvar]
        ring
      · rw [hcov i j h]
        ring
    simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ha]
    rcases eq_or_ne (seY k) 0 with hs | hs
    · simp [hs]
    rcases eq_or_ne D 0 with hD0 | hD0
    · simp [hD0]
    · field_simp
  refine ⟨hV, ?_⟩
  rw [hV, Real.sqrt_div' _ (sq_nonneg D), Real.sqrt_sq_eq_abs]

/-- **With weights $\hat\beta_{Xk}$, the estimate is the inverse-variance weighted estimate.** Let
$\iota$ be a finite set of genetic variants, with real associations $\hat\beta_{Xk}$ and
$\hat\beta_{Yk}$ with a risk factor and an outcome and real standard errors $\sigma_{Yk}$ of the
$\hat\beta_{Yk}$. With the weights $w_k = \hat\beta_{Xk}$, the summarized-data allele score
estimate $\sum_k w_k \hat\beta_{Yk} \sigma_{Yk}^{-2} / \sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2}$
is the inverse-variance weighted estimate

$$\hat\beta_{SSt} = \frac{\sum_k \hat\beta_{Xk} \hat\beta_{Yk} \sigma_{Yk}^{-2}}{\sum_k
\hat\beta_{Xk}^2 \sigma_{Yk}^{-2}},$$

and its leading-order standard error $\bigl(\sum_k w_k^2 \sigma_{Yk}^{-2}\bigr)^{1/2} /
\bigl|\sum_k w_k \hat\beta_{Xk} \sigma_{Yk}^{-2}\bigr|$ is
$\bigl(\sum_k \hat\beta_{Xk}^2 \sigma_{Yk}^{-2}\bigr)^{-1/2}$, the standard error of the
inverse-variance weighted estimate. Here a quotient by $0$ is $0$ and the power $-1/2$ of $0$ is
$0$, so both identities hold for all such data.

Source: S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on multiple
instrumental variables in Mendelian randomization: comparison of allele score and summarized data
methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.3, equations (4) and (5) and
the second paragraph after them: with the weights $w_k = \hat\beta_{Xk}$ the two estimates are
equal, and the standard error (5) equals the first term of equation (3). -/
theorem alleleScoreEstimate_self (bX bY seY : ι → ℝ) :
    alleleScoreEstimate bX bX bY seY = ivw bX bY seY ∧
      Real.sqrt (∑ k, bX k ^ 2 / seY k ^ 2) / |∑ k, bX k * bX k / seY k ^ 2| =
        (Real.sqrt (∑ k, ivwWeight bX seY k))⁻¹ := by
  have hS : ∑ k, bX k * bX k / seY k ^ 2 = ∑ k, ivwWeight bX seY k :=
    Finset.sum_congr rfl fun k _ => by unfold ivwWeight; ring
  have hS' : ∑ k, bX k ^ 2 / seY k ^ 2 = ∑ k, ivwWeight bX seY k := rfl
  refine ⟨by unfold alleleScoreEstimate ivw; rw [hS], ?_⟩
  rw [hS, hS']
  have hS0 : 0 ≤ ∑ k, ivwWeight bX seY k :=
    Finset.sum_nonneg fun k _ => by unfold ivwWeight; positivity
  rw [abs_of_nonneg hS0]
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hr := Real.sqrt_pos.2 h
    calc Real.sqrt (∑ k, ivwWeight bX seY k) / ∑ k, ivwWeight bX seY k
        = Real.sqrt (∑ k, ivwWeight bX seY k) /
            (Real.sqrt (∑ k, ivwWeight bX seY k) * Real.sqrt (∑ k, ivwWeight bX seY k)) := by
          rw [Real.mul_self_sqrt hS0]
      _ = (Real.sqrt (∑ k, ivwWeight bX seY k))⁻¹ := by
          rw [div_mul_eq_div_div, div_self hr.ne', one_div]

/-- **Equal weights and proportional precisions give a ratio of two meta-analyses.** Let $\iota$
be a finite set of genetic variants, with real associations $\hat\beta_{Xk}$ and $\hat\beta_{Yk}$
with a risk factor and an outcome and real standard errors $\sigma_{Xk}$ and $\sigma_{Yk}$ of
these, and suppose that $\sigma_{Xk}^{-2} = c\,\sigma_{Yk}^{-2}$ for every $k$, for a real
$c \ne 0$. Then with equal weights $w_k = 1$ the summarized-data allele score estimate
$\sum_k \hat\beta_{Yk} \sigma_{Yk}^{-2} / \sum_k \hat\beta_{Xk} \sigma_{Yk}^{-2}$ is the ratio

$$\frac{\sum_k \sigma_{Yk}^{-2} \hat\beta_{Yk} \big/ \sum_k \sigma_{Yk}^{-2}}{\sum_k
\sigma_{Xk}^{-2} \hat\beta_{Xk} \big/ \sum_k \sigma_{Xk}^{-2}}$$

of the inverse-variance weighted means of the variant–outcome and of the variant–risk-factor
associations, the estimates of two fixed-effect meta-analyses. Here $\sigma^{-2}$ is $0$ for
$\sigma = 0$, and a quotient by $0$ is $0$.

Source: derived here, for S. Burgess, F. Dudbridge and S. G. Thompson, "Combining information on
multiple instrumental variables in Mendelian randomization: comparison of allele score and
summarized data methods", Statistics in Medicine 35(11) (2016), 1880–1906, Section 3.2, the
paragraph after equation (2), which calls the estimate with equal weights equivalent to this
ratio, as the $\sigma_{Xk}^{-2}$ are approximately proportional to the $\sigma_{Yk}^{-2}$. -/
theorem alleleScoreEstimate_one_of_inv_sq_eq (bX bY seX seY : ι → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hse : ∀ k, (seX k ^ 2)⁻¹ = c * (seY k ^ 2)⁻¹) :
    alleleScoreEstimate (fun _ => 1) bX bY seY =
      weightedMean (fun k => (seY k ^ 2)⁻¹) bY / weightedMean (fun k => (seX k ^ 2)⁻¹) bX := by
  unfold alleleScoreEstimate weightedMean
  have hX : ∑ k, (seX k ^ 2)⁻¹ * bX k = c * ∑ k, (seY k ^ 2)⁻¹ * bX k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hse]; ring
  have hXS : ∑ k, (seX k ^ 2)⁻¹ = c * ∑ k, (seY k ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hse k
  have hN : ∀ b : ι → ℝ, ∑ k, 1 * b k / seY k ^ 2 = ∑ k, (seY k ^ 2)⁻¹ * b k :=
    fun b => Finset.sum_congr rfl fun k _ => by ring
  rw [hN, hN, hX, hXS, mul_div_mul_left _ _ hc]
  rcases eq_or_ne (∑ k, (seY k ^ 2)⁻¹) 0 with h0 | h0
  · have hz : ∀ k, (seY k ^ 2)⁻¹ = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 h0 k (Finset.mem_univ _)
    simp [hz]
  · rw [div_div_div_cancel_right₀ h0]

end Domains.Biology.StatisticalGenetics.SummarizedAlleleScore
