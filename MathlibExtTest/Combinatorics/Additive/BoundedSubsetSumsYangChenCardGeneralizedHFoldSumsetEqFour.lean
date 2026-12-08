/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsYangChenCardGeneralizedHFoldSumsetEqFour

/-!
# Tests for the Yang–Chen inverse theorem for four terms

Each direction of `yangChen_card_generalizedHFoldSumset_eq_four` on a non-degenerate
concrete instance: attaining the bound forces the gap equation or the progression, and the
gap equation or the progression attains the bound.
-/

namespace MathlibExtTest.Combinatorics.Additive.BoundedSubsetSumsYangChenCardGeneralizedHFoldSumsetEqFour

open MetaMathlibExt

-- Equal outer gaps attain the bound when the middle capacities are one.
theorem card_eq_of_outer_gaps_eq :
    ((generalizedHFoldSumset ![0, 1, 3, 4] ![2, 1, 1, 2] 3).card : ℤ) =
      yangChenBound ![2, 1, 1, 2] 3 :=
  ((yangChen_card_generalizedHFoldSumset_eq_four ![0, 1, 3, 4] (by decide) ![2, 1, 1, 2]
    (by decide) 3 (by decide) (by decide)).1 rfl rfl).mpr (by decide)

-- Missing the bound forces distinct outer gaps when the middle capacities are one.
theorem outer_gaps_ne_of_card_ne :
    (![0, 1, 2, 4] : Fin 4 → ℤ) 1 - (![0, 1, 2, 4] : Fin 4 → ℤ) 0 ≠
      (![0, 1, 2, 4] : Fin 4 → ℤ) 3 - (![0, 1, 2, 4] : Fin 4 → ℤ) 2 := by
  have hcard : ((generalizedHFoldSumset ![0, 1, 2, 4] ![2, 1, 1, 2] 3).card : ℤ) ≠
      yangChenBound ![2, 1, 1, 2] 3 := by decide
  exact fun h => hcard
    (((yangChen_card_generalizedHFoldSumset_eq_four ![0, 1, 2, 4] (by decide) ![2, 1, 1, 2]
      (by decide) 3 (by decide) (by decide)).1 rfl rfl).mpr h)

-- A four-term progression attains the bound with a repeated middle entry.
theorem card_eq_of_isAP :
    ((generalizedHFoldSumset ![0, 2, 4, 6] ![2, 2, 1, 1] 3).card : ℤ) =
      yangChenBound ![2, 2, 1, 1] 3 := by
  have hAP : (Set.range (![0, 2, 4, 6] : Fin 4 → ℤ)).IsAPOfLength 4 := by
    have ha : StrictMono (![0, 2, 4, 6] : Fin 4 → ℤ) := by decide
    refine ⟨0, 2, ?_, ?_⟩
    · rw [ENat.card_congr (Equiv.ofInjective _ ha.injective).symm,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      rfl
    · ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨0, by norm_num, by decide⟩
        · exact ⟨1, by norm_num, by decide⟩
        · exact ⟨2, by norm_num, by decide⟩
        · exact ⟨3, by norm_num, by decide⟩
      · rintro ⟨n, hn, rfl⟩
        have hn' : n < 4 := by exact_mod_cast hn
        interval_cases n
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
  exact ((yangChen_card_generalizedHFoldSumset_eq_four ![0, 2, 4, 6] (by decide) ![2, 2, 1, 1]
    (by decide) 3 (by decide) (by decide)).2 (Or.inl (by decide))).mpr hAP

-- Missing the bound rules out a progression with a repeated middle entry.
theorem not_isAP_of_card_ne :
    ¬ (Set.range (![0, 1, 2, 4] : Fin 4 → ℤ)).IsAPOfLength 4 := by
  have hcard : ((generalizedHFoldSumset ![0, 1, 2, 4] ![2, 2, 1, 1] 3).card : ℤ) ≠
      yangChenBound ![2, 2, 1, 1] 3 := by decide
  exact fun h => hcard
    (((yangChen_card_generalizedHFoldSumset_eq_four ![0, 1, 2, 4] (by decide) ![2, 2, 1, 1]
      (by decide) 3 (by decide) (by decide)).2 (Or.inl (by decide))).mpr h)

-- Attaining the bound forces equal outer gaps when the middle capacities are one.
theorem outer_gaps_eq_of_card_eq :
    (![0, 1, 3, 4] : Fin 4 → ℤ) 1 - (![0, 1, 3, 4] : Fin 4 → ℤ) 0 =
      (![0, 1, 3, 4] : Fin 4 → ℤ) 3 - (![0, 1, 3, 4] : Fin 4 → ℤ) 2 := by
  have hcard : ((generalizedHFoldSumset ![0, 1, 3, 4] ![2, 1, 1, 2] 3).card : ℤ) =
      yangChenBound ![2, 1, 1, 2] 3 := by decide
  exact ((yangChen_card_generalizedHFoldSumset_eq_four ![0, 1, 3, 4] (by decide) ![2, 1, 1, 2]
    (by decide) 3 (by decide) (by decide)).1 rfl rfl).mp hcard

-- Attaining the bound forces a progression with a repeated right middle entry.
theorem isAP_of_card_eq_right :
    (Set.range (![0, 2, 4, 6] : Fin 4 → ℤ)).IsAPOfLength 4 := by
  have hcard : ((generalizedHFoldSumset ![0, 2, 4, 6] ![1, 1, 2, 2] 3).card : ℤ) =
      yangChenBound ![1, 1, 2, 2] 3 := by decide
  exact ((yangChen_card_generalizedHFoldSumset_eq_four ![0, 2, 4, 6] (by decide) ![1, 1, 2, 2]
    (by decide) 3 (by decide) (by decide)).2 (Or.inr (by decide))).mp hcard

end MathlibExtTest.Combinatorics.Additive.BoundedSubsetSumsYangChenCardGeneralizedHFoldSumsetEqFour
