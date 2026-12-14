/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MantelHaenszel
public import Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszelFixedMargin
import Batteries.Tactic.Alias
import Mathlib.Tactic.FieldSimp

/-!
# Mantel–Haenszel summary statistic identities

The summary odds ratio is a weighted average of the stratum odds ratios. The
uncorrected summary chi-square vanishes exactly when the summary odds ratio
is one, by the fixed-margin observed-minus-expected identity.

## References

* N. Mantel and W. Haenszel, *Statistical aspects of the analysis of data from retrospective
  studies of disease*, J. Natl. Cancer Inst. 22 (1959), 719–748, pp. 735–736.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel

open MathlibExt.Probability.Statistics.MantelHaenszel (summaryOddsRatio)
open WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted
  (countVariance expectedCount sub_expectedCount)

/-- The Mantel–Haenszel summary chi-square `(∑_k A_k - ∑_k E(A_k))² / ∑_k V(A_k)`, without the
continuity correction. It is meaningful when `∑_k V(A_k) > 0`; if that sum is `0`, Lean's convention
`x / 0 = 0` makes the value `0`. -/
noncomputable def summaryChiSquare {K : ℕ} (A B C D : Fin K → ℝ) : ℝ :=
  (∑ k, A k - ∑ k, expectedCount (A k) (B k) (C k) (D k)) ^ 2 /
    ∑ k, countVariance (A k) (B k) (C k) (D k)

/-- **`R` is a weighted average of stratum odds ratios** (Mantel and Haenszel 1959, p. 736). For
`K ≥ 1` strata with real cells, positive totals `T_k` and `B_k C_k > 0` for every `k`, `R` equals
`∑_k w_k (A_k D_k / (B_k C_k)) / ∑_k w_k` with weights `w_k = B_k C_k / T_k`.

Source: Mantel and Haenszel (1959), p. 736. -/
public theorem summaryOddsRatio_eq_weighted {K : ℕ} (hK : 0 < K) (A B C D : Fin K → ℝ)
    (hT : ∀ k, 0 < A k + B k + C k + D k) (hBC : ∀ k, 0 < B k * C k) :
    summaryOddsRatio A B C D =
      (∑ k, B k * C k / (A k + B k + C k + D k) * (A k * D k / (B k * C k))) /
        ∑ k, B k * C k / (A k + B k + C k + D k) := by
  have _ := hK
  unfold summaryOddsRatio
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hB := (mul_ne_zero_iff.mp (hBC k).ne').1
  have hC := (mul_ne_zero_iff.mp (hBC k).ne').2
  field_simp [hB, hC, (hT k).ne']

/-- **`R = 1` exactly when observed equals expected** (Mantel and Haenszel 1959, p. 736). For `K`
strata with real cells, positive totals `T_k` and `∑_k B_k C_k / T_k > 0`, `R = 1` if and only
if `∑_k A_k = ∑_k E(A_k)`.

Source: Mantel and Haenszel (1959), p. 736. -/
public theorem summaryOddsRatio_eq_one_iff {K : ℕ} (A B C D : Fin K → ℝ)
    (hT : ∀ k, 0 < A k + B k + C k + D k)
    (hpos : 0 < ∑ k, B k * C k / (A k + B k + C k + D k)) :
    summaryOddsRatio A B C D = 1 ↔
      ∑ k, A k = ∑ k, expectedCount (A k) (B k) (C k) (D k) := by
  -- By `sub_expectedCount`, `∑ A - ∑ E(A) = ∑ A D / T - ∑ B C / T`.
  have hdiff : ∑ k, A k - ∑ k, expectedCount (A k) (B k) (C k) (D k) =
      ∑ k, A k * D k / (A k + B k + C k + D k) -
        ∑ k, B k * C k / (A k + B k + C k + D k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [sub_expectedCount (hT k), sub_div]
  rw [summaryOddsRatio, div_eq_one_iff_eq hpos.ne', ← sub_eq_zero, ← hdiff, sub_eq_zero]

/-- **The summary chi-square vanishes exactly when `R = 1`** (Mantel and Haenszel 1959,
pp. 735–736). For `K` strata with real cells, positive totals `T_k`, `∑_k B_k C_k / T_k > 0` and
`∑_k V(A_k) > 0`, the uncorrected summary chi-square is `0` if and only if `R = 1`.

Source: Mantel and Haenszel (1959), pp. 735–736. -/
public theorem summaryChiSquare_eq_zero_iff {K : ℕ} (A B C D : Fin K → ℝ)
    (hT : ∀ k, 0 < A k + B k + C k + D k)
    (hpos : 0 < ∑ k, B k * C k / (A k + B k + C k + D k))
    (hV : 0 < ∑ k, countVariance (A k) (B k) (C k) (D k)) :
    summaryChiSquare A B C D = 0 ↔ summaryOddsRatio A B C D = 1 := by
  rw [summaryChiSquare, div_eq_zero_iff, or_iff_left hV.ne', sq_eq_zero_iff,
    sub_eq_zero, ← summaryOddsRatio_eq_one_iff A B C D hT hpos]

end Domains.Biology.StatisticalGenetics.AssociationTests.MantelHaenszel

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
