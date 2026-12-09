/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.RankProductIntegralBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for rank product recursion and integral bounds

These examples apply
`WantedExt.Biology.RankProductIntegralBoundsWanted.rankProduct_null_recursion_integralBound`
to three ranks, including two replicates, fractional thresholds and interior integral bounds.

## Main results

The examples check both zero-replicate branches, the support and saturation counts,
both recursion forms, the probability at product two and integral bounds at two
and five halves.

## References

* T. Heskes, R. Eisinga and R. Breitling, "A fast algorithm for determining bounds
  and accurate approximate p-values of the rank product statistic for replicate
  experiments", BMC Bioinformatics 15 (2014) 367, Methods, Eq (1), Theorem 1 with Eqs (2)
  and (3) (proof in Additional file 1), and the constraint after Eq (4) and Eq (5),
  https://doi.org/10.1186/s12859-014-0367-1, PMCID PMC4245829.
-/

public section

namespace DomainsTest.Biology.Omics.RankProductIntegralBounds

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.RankProduct
open WantedExt.Biology.RankProductIntegralBoundsWanted
open scoped BigOperators ENNReal

private lemma count_zero_three (ρ : ℝ) :
    rankProductCount 3 0 ρ = if 1 ≤ ρ then 1 else 0 := by
  have h := (rankProduct_null_recursion_integralBound 3 (by decide)).2.1 ρ
  split_ifs with hρ
  · exact_mod_cast (by simpa only [ite_eq_left hρ] using h :
      (rankProductCount 3 0 ρ : ℝ) = 1)
  · exact_mod_cast (by simpa only [ite_eq_right hρ] using h :
      (rankProductCount 3 0 ρ : ℝ) = 0)

private lemma count_one_three (ρ : ℝ) :
    rankProductCount 3 1 ρ =
      ∑ r ∈ Finset.Icc 1 3, if (1 : ℝ) ≤ ρ / ((r : ℕ) : ℝ) then 1 else 0 := by
  rw [(rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.2.1 0 ρ]
  simp_rw [count_zero_three]

example : rankProductCount 3 0 (1 / 2) = 0 := by
  norm_num [count_zero_three]

example : rankProductCount 3 0 2 = 1 := by
  norm_num [count_zero_three]

example : rankProductUpperBound 3 0 (1 / 2) = 0 := by
  rw [(rankProduct_null_recursion_integralBound 3 (by decide)).2.2.1]
  norm_num [count_zero_three]

example : rankProductUpperBound 3 0 2 = 1 := by
  rw [(rankProduct_null_recursion_integralBound 3 (by decide)).2.2.1]
  norm_num [count_zero_three]

example : rankProductCount 3 2 (1 / 2) = 0 :=
  (rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.1 2 (1 / 2)
    (by norm_num)

example : rankProductCount 3 2 9 = 9 := by
  exact (rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.1 2 9
    (by norm_num)

example : rankProductCount 3 2 10 = 9 := by
  exact (rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.1 2 10
    (by norm_num)

private lemma count_two_at_two : rankProductCount 3 2 2 = 3 := by
  have hI : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [(rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.2.1 1 2]
  norm_num [hI, count_one_three, -Finset.sum_boole]

private lemma count_two_at_five_halves : rankProductCount 3 2 (5 / 2) = 3 := by
  have hI : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [(rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.2.1 1 (5 / 2)]
  norm_num [hI, count_one_three, -Finset.sum_boole]

example : rankProductCount 3 2 2 =
    rankProductCount 3 1 2 + rankProductCount 3 1 1 + rankProductCount 3 1 (2 / 3) := by
  have hI : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h := (rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.2.1 1 2
  simpa [hI, add_assoc] using h

example : rankProductCount 3 2 2 = rankProductCount 3 1 2 + rankProductCount 3 1 1 := by
  have hI : Finset.Icc 2 3 = {2, 3} := by decide
  have h := (rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.2.2.1 1 2
  convert h using 1; norm_num [hI, Finset.sum_filter]

example : Measure.pi (fun _ : Fin 2 => uniformOn (Set.Icc 1 3 : Set ℕ))
    {r | ((∏ i, r i : ℕ) : ℝ) ≤ 2} = (1 / 3 : ℝ≥0∞) := by
  rw [(rankProduct_null_recursion_integralBound 3 (by decide)).1 2 2, count_two_at_two]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp) (by simp)) (by simp)).mp
  norm_num [ENNReal.toReal_div]

example : (3 : ℝ) ≤ rankProductUpperBound 3 2 2 := by
  have h := (rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.2.2.2 2 2
    (by norm_num)
  simpa only [count_two_at_two, Nat.cast_ofNat] using h

example : (3 : ℝ) ≤ rankProductUpperBound 3 2 (5 / 2) := by
  have h := (rankProduct_null_recursion_integralBound 3 (by decide)).2.2.2.2.2.2.2 2 (5 / 2)
    (by norm_num)
  simpa only [count_two_at_five_halves, Nat.cast_ofNat] using h

end DomainsTest.Biology.Omics.RankProductIntegralBounds
