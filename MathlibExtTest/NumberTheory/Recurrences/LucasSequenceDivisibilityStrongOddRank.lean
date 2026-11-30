/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasPseudoprimeOddPartCertificate

/-! # Regression tests for Lucas pseudoprimes of odd rank -/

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

example (hL : IsNondegenerateLucasPair params.p params.q) : IsStrongLucasPseudoprime params 49 :=
  isStrongLucasPseudoprime_of_odd_lucasRankOfAppearance params hL 49 pseudoprime_certificate.1
    (by rw [rank_eq_three]; decide)
