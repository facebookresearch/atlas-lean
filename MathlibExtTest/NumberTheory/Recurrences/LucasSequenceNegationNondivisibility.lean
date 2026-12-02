/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation

/-! # Nondivisibility tests for positive and negative Lucas parameters -/

open MetaMathlibExt

private def fibPair : LucasSequenceParams := ⟨1, -1, by decide⟩

private theorem fibPair₂ : lucasU fibPair 2 = 1 := by
  norm_num [fibPair, lucasU_eq_sum_choose _ (r := 2) (by decide)]

private theorem fibPair₃ : lucasU fibPair 3 = 2 := by
  norm_num [fibPair, lucasU_eq_sum_choose _ (r := 3) (by decide), Finset.sum_range_succ]

-- At n = 3 and k = 2, the sequence terms are 2 and 1.
example : ¬ lucasU fibPair 3 ∣ lucasU fibPair 2 := by
  rw [fibPair₃, fibPair₂]
  decide

-- Negating P keeps U₃ = 2 and changes U₂ to -1.
example : ¬ lucasU ⟨-fibPair.p, fibPair.q, fibPair.q_ne_zero⟩ 3 ∣
    lucasU ⟨-fibPair.p, fibPair.q, fibPair.q_ne_zero⟩ 2 := by
  rw [(lucasU_lucasV_neg_p fibPair 3).1, (lucasU_lucasV_neg_p fibPair 2).1, fibPair₃, fibPair₂]
  decide

-- Positive Q, with the smaller index equal to 1: U₃ = 7 does not divide U₁ = 1.
example : ¬ lucasU ⟨3, 2, by decide⟩ 3 ∣ lucasU ⟨3, 2, by decide⟩ 1 := by
  rw [show lucasU ⟨3, 2, by decide⟩ 3 = 7 by
    norm_num [lucasU_eq_sum_choose _ (r := 3) (by decide), Finset.sum_range_succ],
    show lucasU ⟨3, 2, by decide⟩ 1 = 1 by
      norm_num [lucasU_eq_sum_choose _ (r := 1) (by decide)]]
  decide

example : ¬ lucasU fibPair 3 ∣ lucasU fibPair 2 :=
  not_lucasU_dvd_lucasU_of_lt fibPair (by norm_num [fibPair]) (by norm_num [fibPair])
    3 (by decide) 2 (by decide) (by decide)
