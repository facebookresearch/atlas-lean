/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.ACMGAMPCombiningRules
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Bayesian consistency of the ACMG/AMP combining rules

These tests derive posterior reclassifications of both inconsistent rules, the failure of
unrounded classification for each of the five rounded rules, classification of the other
seven pathogenic rules, and strict posterior ordering of the three benign combinations.

Source: S. V. Tavtigian, M. S. Greenblatt, S. M. Harrison et al.,
"Modeling the ACMG/AMP variant classification guidelines as a Bayesian
classification framework", Genetics in Medicine (2018), Results and Table 1,
https://doi.org/10.1038/gim.2017.210.
-/

public section

namespace DomainsTest.Biology.StatisticalGenetics.ACMGAMPCombiningRules

open WantedExt.Biology.ACMGAMPCombiningRulesWanted
open WantedExt.Biology.ExponentiallyScaledOddsWanted

example : classify (posterior 4) = .likelyPathogenic ∧ ¬ consistent 4 := by
  rcases bayesian_consistency with ⟨_, h4, _, _, _, _, _, _, hall⟩
  constructor
  · rw [classify, h4.2.2.1]
    norm_num
  · exact (hall 4).mpr (Or.inl rfl)

example : classify (posterior 8) = .pathogenic ∧
    4 * combinedOdds 4 < combinedOdds 8 ∧ ¬ consistent 8 := by
  rcases bayesian_consistency with ⟨_, h4, h8, _, _, _, _, _, hall⟩
  have hp : 99 / 100 < posterior 8 := h8.2.2.2.2.1
  have hb := abs_sub_lt_iff.mp h8.2.2.1
  refine ⟨?_, ?_, (hall 8).mpr (Or.inr rfl)⟩
  · simp only [classify, ite_eq_left hp]
  · rw [h4.2.1]
    linarith [hb.1, hb.2]

example : ∀ i : Fin 5,
    let r : Fin 17 := ⟨9 + i.val, by have := i.isLt; omega⟩
    ¬ inBand .likelyPathogenic (posterior r) ∧
      roundThree (posterior r) = 0.900 ∧ consistent r := by
  intro i r
  rcases bayesian_consistency with ⟨_, _, _, hr, _, _, _, _, _⟩
  obtain ⟨_, _, _, _, hp, he, _, hc⟩ := hr r (by dsimp [r]; omega) (by dsimp [r]; omega)
  refine ⟨?_, he, hc⟩
  rintro ⟨hl, _⟩
  linarith

example : ∀ i : Fin 7,
    let r : Fin 17 := ![0, 1, 2, 3, 5, 6, 7] i
    classify (posterior r) = .pathogenic ∧ consistent r := by
  intro i r
  rcases bayesian_consistency with ⟨_, _, _, _, hp, _, _, _, _⟩
  have hu : r.val < 8 := by fin_cases i <;> decide
  have hne : r ≠ 4 := by fin_cases i <;> decide
  obtain ⟨_, hband, hc⟩ := hp.2 r hu hne
  change 99 / 100 < posterior r at hband
  exact ⟨by simp only [classify, ite_eq_left hband], hc⟩

example : posterior 14 < posterior 15 ∧ posterior 15 < posterior 16 ∧
    consistent 14 ∧ consistent 15 ∧ consistent 16 := by
  rcases bayesian_consistency with ⟨_, _, _, _, _, h14, h15, h16, _⟩
  have hb14 := abs_sub_lt_iff.mp h14.2.1
  have hb15 := abs_sub_lt_iff.mp h15.2.1
  have hb16 := abs_sub_lt_iff.mp h16.2.2.2.1
  exact ⟨by linarith [hb14.1, hb15.2], by linarith [hb15.1, hb16.2],
    h14.2.2.2, h15.2.2.2, h16.2.2.2.2.2⟩

end DomainsTest.Biology.StatisticalGenetics.ACMGAMPCombiningRules
