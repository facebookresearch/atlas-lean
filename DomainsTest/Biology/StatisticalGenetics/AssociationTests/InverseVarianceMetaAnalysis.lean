/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.InverseVarianceMetaAnalysis

/-! # Tests for the inverse-variance fixed-effects test and $I^2$

The heterogeneity index on small examples: two studies with variances $(1, 4)$ and estimates
$(1, -4)$ (combined estimate $0$, $Q = 5$, $I^2 = 4/5$); three studies with unit variances whose
$Q$ is below its degrees of freedom ($I^2 = 0$ by the truncation); and identical estimates
($Q = 0$, $I^2 = 0$ by the convention). The statistic $T$ on the first example is $0$, and the
chi-square law applies to two independent Gaussian estimates.
-/

namespace DomainsTest.Biology.StatisticalGenetics.InverseVarianceMetaAnalysis

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis
open Domains.Biology.StatisticalGenetics.GenomicControlInflationFactor
open Domains.Biology.StatisticalGenetics.InverseVarianceMetaAnalysis

/-- Two studies with variances $(1, 4)$ and estimates $(1, -4)$: $I^2 = 4/5$. -/
example : heterogeneityIndex ![1, 4] ![1, -4] = 4 / 5 := by
  norm_num [heterogeneityIndex, cochranQ, inverseVarianceWeights, Fin.sum_univ_two]

/-- On the same studies the combined estimate is $0$, so $T = 0$. -/
example : ivwStat ![1, 4] ![1, -4] = 0 := by
  norm_num [ivwStat, inverseVarianceWeights, Fin.sum_univ_two]

/-- Three unit-variance studies with estimates $(0, 1, 1)$: $Q = 2/3 < 2$, so $I^2 = 0$. -/
example : heterogeneityIndex ![1, 1, 1] ![0, 1, 1] = 0 := by
  norm_num [heterogeneityIndex, cochranQ, inverseVarianceWeights, Fin.sum_univ_three]

/-- Three unit-variance studies with estimates $(0, 0, 3)$: $Q = 6$, so $I^2 = 2/3$. -/
example : heterogeneityIndex ![1, 1, 1] ![0, 0, 3] = 2 / 3 := by
  norm_num [heterogeneityIndex, cochranQ, inverseVarianceWeights, Fin.sum_univ_three]

/-- Identical estimates: $Q = 0$, and $I^2 = 0$ by the convention. -/
example : heterogeneityIndex ![1, 1] ![1, 1] = 0 := by
  norm_num [heterogeneityIndex, cochranQ, inverseVarianceWeights, Fin.sum_univ_two]

/-- Two independent Gaussian estimates with variances $1$ and $4$ and true effect $0$: $T$ is
chi-square with one degree of freedom. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin 2 → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 ((![1, 4] : Fin 2 → ℝ) i).toNNReal) P)
    (hind : iIndepFun X P) :
    HasLaw (fun ω => ivwStat ![1, 4] fun i => X i ω) (chiSquareMeasure 1) P :=
  hasLaw_ivwStat two_pos (fun i => by fin_cases i <;> norm_num) hlaw hind

end DomainsTest.Biology.StatisticalGenetics.InverseVarianceMetaAnalysis
