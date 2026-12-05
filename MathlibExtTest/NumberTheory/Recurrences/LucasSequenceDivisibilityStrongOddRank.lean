/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasPseudoprimeOddPartCertificate

/-! # Regression tests for Lucas pseudoprimes of odd rank

## References

- The nondegeneracy test adapts the norm argument in `nondegenerate_four_neg_one` from
  `MathlibExtTest/NumberTheory/Recurrences/`,
  `LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime.lean`.
-/

open MetaMathlibExt

private def params : LucasSequenceParams := ⟨19, 18, by decide⟩

-- The recurrence starting at 0, 1 gives 1, 19, 343 at the first three positive indices.
private theorem u₁ : lucasU params 1 = 1 := by
  rw [lucasU_eq_sum_choose params (by decide)]
  norm_num [params, Finset.sum_range_succ]

private theorem u₂ : lucasU params 2 = 19 := by
  rw [lucasU_eq_sum_choose params (by decide)]
  norm_num [params, Finset.sum_range_succ]

private theorem u₃ : lucasU params 3 = 343 := by
  rw [lucasU_eq_sum_choose params (by decide)]
  norm_num [params, Finset.sum_range_succ]

private theorem dvd_u₃ : (49 : ℤ) ∣ lucasU params 3 := by rw [u₃]; decide

private theorem rank_eq_three : lucasRankOfAppearance params 49 = 3 := by
  have hle := lucasRankOfAppearance_le_of_dvd params (r := 3) (by decide) dvd_u₃
  obtain ⟨hpos, hdiv⟩ := lucasRankOfAppearance_spec params ⟨3, by decide, dvd_u₃⟩
  by_contra hne
  have hlt : lucasRankOfAppearance params 49 < 3 := lt_of_le_of_ne hle hne
  generalize lucasRankOfAppearance params 49 = r at hpos hdiv hlt
  interval_cases r
  · rw [u₁] at hdiv
    norm_num at hdiv
  · rw [u₂] at hdiv
    norm_num at hdiv

-- An independent certificate: D = 289, (D/49) = 1, and 48 = 2^4 * 3.
private theorem pseudoprime_certificate :
    IsLucasPseudoprime params 49 ∧ IsStrongLucasPseudoprime params 49 := by
  refine isLucasPseudoprime_and_isStrongLucasPseudoprime_of_dvd_lucasU_oddPart
    params (s := 4) (d := 3) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) ?_ dvd_u₃
  norm_num [params]

example : Odd (lucasRankOfAppearance params 49) ∧ IsStrongLucasPseudoprime params 49 :=
  ⟨rank_eq_three ▸ (by decide : Odd 3), pseudoprime_certificate.2⟩

-- Equal root norms would give `19 ≤ 2 * ‖β‖` and `‖β‖² = 18`, hence `361 ≤ 72`.
private theorem nondegenerate_nineteen_eighteen : IsNondegenerateLucasPair 19 18 := by
  refine ⟨by norm_num, fun α β hsum hprod hfin => ?_⟩
  have hprod_norm := congrArg norm hprod
  rw [norm_mul] at hprod_norm
  norm_num at hprod_norm
  have hβ : ‖β‖ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod_norm
    norm_num at hprod_norm
  have hquot := hfin.norm_eq_one
  rw [norm_div] at hquot
  have hnorm := (div_eq_one_iff_eq hβ).mp hquot
  rw [hnorm] at hprod_norm
  have htri := norm_add_le α β
  rw [hsum, hnorm] at htri
  norm_num at htri
  have hsq := mul_le_mul htri htri (by norm_num) (add_nonneg (norm_nonneg β) (norm_nonneg β))
  nlinarith only [hsq, hprod_norm]

example : IsStrongLucasPseudoprime params 49 :=
  isStrongLucasPseudoprime_of_odd_lucasRankOfAppearance params
    nondegenerate_nineteen_eighteen 49 pseudoprime_certificate.1
    (by rw [rank_eq_three]; decide)
