/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Mantel–Haenszel summary chi-square and summary odds ratio

For `K` strata, stratum `k` is a 2 × 2 table with cells `A_k, B_k` (exposed, unexposed cases),
`C_k, D_k` (exposed, unexposed controls), margins `N₁ = A + B`, `N₂ = C + D`, `M₁ = A + C`,
`M₂ = B + D` and total `T`. With all margins fixed, under the null hypothesis of no association
between exposure and disease, `A_k` has the hypergeometric law with mean `E(A) = N₁ M₁ / T` and
variance `V(A) = N₁ N₂ M₁ M₂ / (T² (T - 1))`. These moments are already proved in
`MathlibExt.Probability.Distributions.Hypergeometric` (`sum_mul_hypergeometricReal` and
`sum_sq_sub_mean_mul_hypergeometricReal`, with population `T`, `M₁` marked items and `N₁` draws).
The conditional hypergeometric law given the margins is the two-class case of
`measureReal_caseCount_genotypeTotal` in
`Domains.Biology.StatisticalGenetics.AssociationTests.CochranArmitageFixedMargin`.

Recorded here are the remaining identities of Mantel and Haenszel: `A - E(A) = (A D - B C) / T` and
the single-table corrected chi-square; the summary statistic `(∑ A - ∑ E(A))² / ∑ V(A)`; and the
summary odds ratio `R = ∑ (A D / T) / ∑ (B C / T)` (which Mantel and Haenszel call the summary
relative risk, since the odds ratio approximates the relative risk for a rare disease), a weighted
average of the stratum odds ratios with weights `B C / T`, equal to the common odds ratio when the
strata share one, and equal to `1` exactly when `∑ A = ∑ E(A)`. Consistency of `R` under
sparse-stratum or large-stratum asymptotics is a later result and is not stated here.

The summary odds-ratio definition and its common-odds-ratio recovery theorem are defined and
proved in `MathlibExt.Probability.Statistics.MantelHaenszel` and publicly imported here.

Sources: N. Mantel and W. Haenszel, "Statistical aspects of the analysis of data from
retrospective studies of disease", J. Natl. Cancer Inst. 22 (1959) 719–748, pp. 734–736.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszelIdentities
import Batteries.Tactic.Alias

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted

@[deprecated (since := "2026-12-03")]
noncomputable alias summaryChiSquare :=
  Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel.summaryChiSquare

@[deprecated (since := "2026-12-03")]
alias summaryOddsRatio_eq_weighted :=
  Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel.summaryOddsRatio_eq_weighted

@[deprecated (since := "2026-12-03")]
alias summaryOddsRatio_eq_one_iff :=
  Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel.summaryOddsRatio_eq_one_iff

@[deprecated (since := "2026-12-03")]
alias summaryChiSquare_eq_zero_iff :=
  Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel.summaryChiSquare_eq_zero_iff

end WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted
