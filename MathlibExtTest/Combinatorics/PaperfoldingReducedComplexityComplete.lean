/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PaperfoldingReducedComplexityComplete

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.PaperfoldingReducedComplexityComplete

open MathlibExt.Combinatorics.ReducedComplexitiesWanted

-- Positive checks at concrete lengths for all four theorems.

example : rhoRed paperfoldingSeq 3 = 6 :=
  rhoRed_paperfolding_eight_mul_add_three 0

example : rhoRed paperfoldingSeq 13 = 6 :=
  rhoRed_paperfolding_eight_mul_add_five 1

example : rhoRed paperfoldingSeq 15 = 6 :=
  rhoRed_paperfolding_eight_mul_add_seven 1

example : rhoRed paperfoldingSeq 9 = 4 :=
  (rhoRed_paperfolding_mod_eight 9 (by omega)).1 (Or.inr (Or.inl rfl))

example : rhoRed paperfoldingSeq 11 = 6 :=
  (rhoRed_paperfolding_mod_eight 11 (by omega)).2 (Or.inl rfl)

-- Negative check: `n ≥ 2` is necessary in `rhoRed_paperfolding_mod_eight` (`n = 1` has `1 % 8 = 1`
-- yet `rhoRed paperfoldingSeq 1 = 2 ≠ 4`).
example : rhoRed paperfoldingSeq 1 ≠ 4 := by
  have h : rhoRed paperfoldingSeq 1 ≤ 2 := by
    rw [rhoRed, InfiniteWord.factorSet, ← Set.range_comp]
    have hsub : Set.range (fun i => redWord (InfiniteWord.factorList paperfoldingSeq 1 i)) ⊆
        {[false], [true]} := by
      rintro w ⟨i, rfl⟩
      simp only [InfiniteWord.factorList, List.ofFn_succ, List.ofFn_zero, InfiniteWord.factor_apply,
        Fin.val_zero, Nat.add_zero, redWord, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases paperfoldingSeq i <;> simp
    calc
      (Set.range (fun i => redWord (InfiniteWord.factorList paperfoldingSeq 1 i))).ncard
        ≤ ({[false], [true]} : Set (List Bool)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_pair (by decide)]
  omega

end MathlibExtTest.Combinatorics.PaperfoldingReducedComplexityComplete
