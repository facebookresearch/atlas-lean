/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.FixedEffectsMetaAnalysis
public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControlInflationFactor
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Statistics.CochranQ

/-! # Inverse-variance fixed-effects meta-analysis: the association test and $I^2$

At one SNP, $k$ studies report effect estimates $X_i$ with variances $v_i > 0$. The
inverse-variance fixed-effects meta-analysis combines them into
$\hat\beta = \sum_i w_i X_i$ with the weights $w_i = v_i^{-1} / \sum_l v_l^{-1}$, whose variance
is $V = (\sum_i v_i^{-1})^{-1}$, and tests association with the statistic $T = \hat\beta^2 / V$.
Heterogeneity between the studies is measured by Cochran's statistic
$Q = \sum_i v_i^{-1} (X_i - \hat\beta)^2$ and the index $I^2 = \max(0, (Q - (k - 1))/Q)$.

## Main definitions

- `heterogeneityIndex`: the heterogeneity index $I^2$.

## Main results

- `hasLaw_ivwStat`: for independent Gaussian estimates with known variances and true effect
  $0$, the statistic $T$ has the chi-square law with one degree of freedom.

## Notes

The statistic $T$ is `GenomicControlInflationFactor.ivwStat`, Cochran's statistic is
`MetaAnalysis.cochranQ` and the weights are `MetaAnalysis.inverseVarianceWeights`. The proof:
$T$ is the square of the fixed-effects $z$ statistic
$\sum_i v_i^{-1} X_i / (\sum_i v_i^{-1})^{1/2}$, which is standard normal for these estimates
(`fixedEffects_likelihoodRatio`), and the square of a standard normal variable has the chi-square
law with one degree of freedom (`ProbabilityTheory.gaussianReal_map_sq`).

The index takes the value $0$ when $Q = 0$, by the convention $x / 0 = 0$. The source defines
$I^2 = (Q - (k - 1))/Q$, without the truncation at $0$; the truncation is that of Higgins,
Thompson, Deeks and Altman (2003).

Not stated here: that $T$ is approximately chi-square when the variances are estimated, that it
is the meta-analysis association test, and the reading of $I^2$ as the share of the variability
of the estimates due to heterogeneity between studies.

## References

- R. Mägi and A. P. Morris, "GWAMA: software for genome-wide association meta-analysis", BMC
  Bioinformatics 11 (2010), 288, doi:10.1186/1471-2105-11-288: Implementation, "Fixed-effects
  meta-analysis" and "Testing for heterogeneity between studies".
- J. P. T. Higgins, S. G. Thompson, J. J. Deeks and D. G. Altman, "Measuring inconsistency in
  meta-analyses", BMJ 327(7414) (2003), 557–560, doi:10.1136/bmj.327.7414.557: "Quantifying
  heterogeneity: a better approach".
- T. B. Huedo-Medina, J. Sánchez-Meca, F. Marín-Martínez and J. Botella, "Assessing heterogeneity
  in meta-analysis: Q statistic or $I^2$ index?", Psychological Methods 11(2) (2006), 193–206,
  doi:10.1037/1082-989X.11.2.193 (not read).
- J. P. T. Higgins and S. G. Thompson, "Quantifying heterogeneity in a meta-analysis",
  Statistics in Medicine 21(11) (2002), 1539–1558, doi:10.1002/sim.1186 (not read).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.InverseVarianceMetaAnalysis

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis
open Domains.Biology.StatisticalGenetics.GenomicControlInflationFactor
open WantedExt.Biology.FixedEffectsMetaAnalysisWanted

/-- The statistic $T$ is the square of the fixed-effects $z$ statistic with no between-study
variance. -/
private theorem ivwStat_eq_zStatistic_sq {k : ℕ} (hk : 0 < k) {v : Fin k → ℝ}
    (hv : ∀ i, 0 < v i) (x : Fin k → ℝ) : ivwStat v x = zStatistic v 0 x ^ 2 := by
  obtain ⟨-, -, hz, -⟩ := (fixedEffects_likelihoodRatio.{0} k hk v hv x).1 0 le_rfl
  have hS : 0 < ∑ i, (v i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.2 (hv i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  simp only [add_zero] at hz
  rw [hz, div_pow, Real.sq_sqrt hS.le, ivwStat, sum_inverseVarianceWeights_mul]
  field_simp

/-- **Chi-square law of the inverse-variance fixed-effects statistic.** Let $k \ge 1$, let
$v_1, \dots, v_k > 0$ be real, and let $X_1, \dots, X_k$ be independent real random variables on a
probability space with $X_i \sim \mathcal N(0, v_i)$. Let $\hat\beta = \sum_i w_i X_i$ with the
inverse-variance weights $w_i = v_i^{-1} / \sum_l v_l^{-1}$, and let
$V = (\sum_i v_i^{-1})^{-1}$. Then $T = \hat\beta^2 / V$ has the chi-square law with one degree
of freedom.

Source: Mägi and Morris (2010), Implementation, "Fixed-effects meta-analysis", which defines
$\hat\beta$ with these weights, $V$ and $T$, and says that $T$ "has an approximate $\chi^2$
distribution with one degree of freedom"; the exact law for independent Gaussian estimates with
known variances and true effect $0$ is derived here. -/
theorem hasLaw_ivwStat {k : ℕ} (hk : 0 < k) {v : Fin k → ℝ} (hv : ∀ i, 0 < v i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin k → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i).toNNReal) P)
    (hind : iIndepFun X P) :
    HasLaw (fun ω => ivwStat v fun i => X i ω) (chiSquareMeasure 1) P := by
  have hz := (fixedEffects_likelihoodRatio k hk v hv 0).2.1 Ω P X 0 hlaw hind rfl
  have hsq : HasLaw (fun x : ℝ => x ^ 2) (chiSquareMeasure 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussianReal_map_sq⟩
  have h := hsq.comp hz
  have hfun : (fun ω => ivwStat v fun i => X i ω) =
      (fun x : ℝ => x ^ 2) ∘ fun ω => zStatistic v 0 fun i => X i ω := by
    funext ω
    exact ivwStat_eq_zStatistic_sq hk hv _
  rw [hfun]
  exact h

/-- **Heterogeneity index $I^2$.** For real numbers $X_1, \dots, X_k$ (effect estimates) and
$v_1, \dots, v_k$ (their variances), let $Q = \sum_i v_i^{-1} (X_i - \bar X)^2$ be Cochran's
heterogeneity statistic, where $\bar X = \sum_i w_i X_i$ with the inverse-variance weights
$w_i = v_i^{-1} / \sum_l v_l^{-1}$, an inverse or quotient of $0$ being read as $0$. The
heterogeneity index is $I^2 = \max\big(0, (Q - (k - 1))/Q\big)$, the quotient being read as $0$
when $Q = 0$, so that then $I^2 = 0$.

Source: Mägi and Morris (2010), Implementation, "Testing for heterogeneity between studies",
which defines $Q$ and $I^2 = (Q - (k - 1))/Q$, citing Huedo-Medina et al. (2006) and Higgins and
Thompson (2002) for it. The truncation at $0$ is that of Higgins, Thompson, Deeks and Altman
(2003), "Quantifying heterogeneity: a better approach", where $I^2$ is a percentage and "negative
values of $I^2$ are put equal to zero"; the value at $Q = 0$ is introduced here. -/
noncomputable def heterogeneityIndex {k : ℕ} (v X : Fin k → ℝ) : ℝ :=
  max 0 ((cochranQ v X - ((k : ℝ) - 1)) / cochranQ v X)

end Domains.Biology.StatisticalGenetics.InverseVarianceMetaAnalysis
