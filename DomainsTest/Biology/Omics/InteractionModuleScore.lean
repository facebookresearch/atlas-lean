/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.InteractionModuleScore
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for beta-uniform mixture scores of interaction-network nodes

The witness `tests` has two genes with different numbers of observed P-values, as with missing
data: gene `0` has the two P-values `(1/5, 1/2)` and gene `1` the three P-values
`(1/10, 1/4, 3/4)`, both aggregated by their second smallest value (`rank = 1`). Unfolding the
definitions, the aggregated P-values are `binomTail 2 2 (1/2) = 1/4` and
`binomTail 3 2 (1/4) = 5/32`; the second uses three trials, the number observed for gene `1`.
With `a = 1/2` and `τ = 1/5`, gene `0` (`1/4 > 1/5`) scores negatively and gene `1`
(`5/32 < 1/5`) positively, and the score of `{0, 1}` is the sum of the two node scores.
-/

@[expose] public section

open ProbabilityTheory MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Probability.Statistics.BetaUniformMixture
open Domains.Biology.Omics.InteractionModuleScore

namespace DomainsTest.Biology.Omics.InteractionModuleScore

/-- **Non-vacuity witness.** Two genes with `2` and `3` observed P-values, aggregated by their
second smallest value (`rank = 1 < 2, 3`).

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (the ith order
statistic of the P-values of a node, with n corrected for missing P-values). -/
def tests : GeneTests (Fin 2) := ⟨![2, 3], 1, by decide⟩

/-- **Observed test P-values.** `(1/5, 1/2)` for gene `0` and `(1/10, 1/4, 3/4)` for gene `1`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (P-values from
several experiments per node). -/
noncomputable def pvals : (v : Fin 2) → Fin (tests.obs v) → ℝ
  | 0 => (![1 / 5, 1 / 2] : Fin 2 → ℝ)
  | 1 => (![1 / 10, 1 / 4, 3 / 4] : Fin 3 → ℝ)

/-- The second smallest P-value of gene `0` is `1/2`. -/
private theorem orderStatistic_gene0 : orderStatistic (![1 / 5, 1 / 2] : Fin 2 → ℝ) 1 = 1 / 2 := by
  have hs : Tuple.sort (![1 / 5, 1 / 2] : Fin 2 → ℝ) = Equiv.refl _ := by
    rw [Tuple.sort_eq_refl_iff_monotone, Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    norm_num
  unfold orderStatistic
  rw [hs]
  norm_num

/-- The second smallest P-value of gene `1` is `1/4`. -/
private theorem orderStatistic_gene1 :
    orderStatistic (![1 / 10, 1 / 4, 3 / 4] : Fin 3 → ℝ) 1 = 1 / 4 := by
  have hs : Tuple.sort (![1 / 10, 1 / 4, 3 / 4] : Fin 3 → ℝ) = Equiv.refl _ := by
    rw [Tuple.sort_eq_refl_iff_monotone, Fin.monotone_iff_le_succ]
    intro i
    fin_cases i <;> norm_num
  unfold orderStatistic
  rw [hs]
  norm_num

/-- The aggregated P-value of gene `0` is `binomTail 2 2 (1/2) = 1/4`. -/
private theorem aggregated_gene0 : tests.aggregatedPValue pvals 0 = 1 / 4 := by
  unfold GeneTests.aggregatedPValue orderStatisticPValue
  change binomTail 2 (1 + 1) (orderStatistic (![1 / 5, 1 / 2] : Fin 2 → ℝ) 1) = 1 / 4
  rw [orderStatistic_gene0, binomTail, show Finset.Icc (1 + 1) 2 = {2} from by decide]
  norm_num

/-- The aggregated P-value of gene `1` is `binomTail 3 2 (1/4) = 5/32`. -/
private theorem aggregated_gene1 : tests.aggregatedPValue pvals 1 = 5 / 32 := by
  unfold GeneTests.aggregatedPValue orderStatisticPValue
  change binomTail 3 (1 + 1) (orderStatistic (![1 / 10, 1 / 4, 3 / 4] : Fin 3 → ℝ) 1) = 5 / 32
  rw [orderStatistic_gene1, binomTail, show Finset.Icc (1 + 1) 3 = {2, 3} from by decide]
  norm_num [Nat.choose]

/-- **Aggregation uses the number of observed P-values.** The aggregated P-value `5/32` of
gene `1` is the tail with its `3` observed tests, not `binomTail 2 2 (1/4) = 1/16`. -/
example : tests.aggregatedPValue pvals 1 ≠ binomTail 2 2 (1 / 4) := by
  rw [aggregated_gene1, binomTail, show Finset.Icc 2 2 = {2} from by decide]
  norm_num

/-- **Node score of gene `0`.** Unfolding the definitions, its score with `a = 1/2` and
`τ = 1/5` is `(1/2 - 1)(log (1/4) - log (1/5))`, and it is negative since `1/4 > 1/5`. -/
example : tests.nodeScore (1 / 2) (1 / 5) pvals 0 =
      (1 / 2 - 1) * (Real.log (1 / 4) - Real.log (1 / 5)) ∧
    tests.nodeScore (1 / 2) (1 / 5) pvals 0 < 0 := by
  have h : tests.nodeScore (1 / 2) (1 / 5) pvals 0 =
      (1 / 2 - 1) * (Real.log (1 / 4) - Real.log (1 / 5)) := by
    rw [GeneTests.nodeScore, aggregated_gene0, bumScore]
  refine ⟨h, ?_⟩
  rw [h]
  have : Real.log (1 / 5) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

/-- **Node score of gene `1`.** Its score with `a = 1/2` and `τ = 1/5` is
`(1/2 - 1)(log (5/32) - log (1/5))`, and it is positive since `5/32 < 1/5`. -/
example : tests.nodeScore (1 / 2) (1 / 5) pvals 1 =
      (1 / 2 - 1) * (Real.log (5 / 32) - Real.log (1 / 5)) ∧
    0 < tests.nodeScore (1 / 2) (1 / 5) pvals 1 := by
  have h : tests.nodeScore (1 / 2) (1 / 5) pvals 1 =
      (1 / 2 - 1) * (Real.log (5 / 32) - Real.log (1 / 5)) := by
    rw [GeneTests.nodeScore, aggregated_gene1, bumScore]
  refine ⟨h, ?_⟩
  rw [h]
  have : Real.log (5 / 32) < Real.log (1 / 5) := Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

/-- **Subnetwork score.** Unfolding the definition, the score of `{0, 1}` is the sum of the two
node scores, `(1/2 - 1)(log (1/4) - log (1/5)) + (1/2 - 1)(log (5/32) - log (1/5))`. -/
example : tests.subnetworkScore (1 / 2) (1 / 5) pvals {0, 1} =
    (1 / 2 - 1) * (Real.log (1 / 4) - Real.log (1 / 5)) +
      (1 / 2 - 1) * (Real.log (5 / 32) - Real.log (1 / 5)) := by
  rw [GeneTests.subnetworkScore, Finset.sum_pair (by decide), GeneTests.nodeScore,
    GeneTests.nodeScore, aggregated_gene0, aggregated_gene1, bumScore, bumScore]

/-- **The empty subnetwork scores `0`.** -/
example : tests.subnetworkScore (1 / 2) (1 / 5) pvals ∅ = 0 := by
  rw [GeneTests.subnetworkScore, Finset.sum_empty]

/-- **Sign test through `nodeScore_pos_iff`.** Gene `1`, with aggregated P-value
`5/32 < 1/5`, scores positively. -/
example : 0 < tests.nodeScore (1 / 2) (1 / 5) pvals 1 := by
  rw [tests.nodeScore_pos_iff (by norm_num) (by norm_num) (by rw [aggregated_gene1]; norm_num),
    aggregated_gene1]
  norm_num

end DomainsTest.Biology.Omics.InteractionModuleScore
