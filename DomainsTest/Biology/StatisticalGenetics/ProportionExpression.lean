/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ProportionExpression
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Proportion expression on three transcripts

These tests apply `pext_properties` to expression levels `(2, 3, 5)` with the
first and third transcripts affected. They check bounds, rescaling by three,
the weighted representation, and normalization on this positive profile.

Sources: B. B. Cummings, K. J. Karczewski, J. A. Kosmicki et al., "Transcript
expression-aware annotation improves rare variant interpretation", Nature 581
(2020), 452–458, Results ("pext score summarizes isoform expression", Figs. 2–3)
and Methods, https://doi.org/10.1038/s41586-020-2329-2, PMCID PMC7334198.
-/

namespace DomainsTest.Biology.ProportionExpression

open WantedExt.Biology.ProportionExpressionWanted

private def expression (t : Fin 3) : ℝ :=
  if t = 0 then 2 else if t = 1 then 3 else 5

private def affected : Finset (Fin 3) := {0, 2}

private theorem expression_nonneg : ∀ t, 0 ≤ expression t := by
  intro t
  fin_cases t <;> norm_num [expression]

private theorem total_positive : 0 < totalExpression 3 expression := by
  norm_num [totalExpression, Fin.sum_univ_succ, expression]

private theorem pext_value : pext 3 expression affected = 7 / 10 := by
  norm_num [pext, annotationExpression, totalExpression, affected,
    Fin.sum_univ_succ, expression]

private theorem pext_bounds :
    0 ≤ pext 3 expression affected ∧ pext 3 expression affected ≤ 1 :=
  (pext_properties 3 expression affected expression_nonneg total_positive).1

private theorem rescaled_value :
    pext 3 (fun t => 3 * expression t) affected = 7 / 10 := by
  rw [(pext_properties 3 expression affected expression_nonneg total_positive).2.1
    3 (by norm_num)]
  exact pext_value

private theorem affected_weights :
    (∑ t ∈ affected, transcriptWeight 3 expression t) = 7 / 10 := by
  rw [← (pext_properties 3 expression affected expression_nonneg total_positive).2.2.1]
  exact pext_value

private theorem weights_sum_one : (∑ t, transcriptWeight 3 expression t) = 1 :=
  (pext_properties 3 expression affected expression_nonneg total_positive).2.2.2

end DomainsTest.Biology.ProportionExpression
