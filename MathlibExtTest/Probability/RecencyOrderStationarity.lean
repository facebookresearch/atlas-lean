/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RecencyOrderStationarity
import Mathlib.Tactic

/-! # Three unequally requested keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.4.2 pp. 35–38 gives walk context. These exact request-chain
probabilities and the distinction between partial and complete orders are checked here. -/

open MathlibExt.Probability.RecencyOrder Finset

private noncomputable def p : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

example : prob p [0, 1, 2] = 1 / 3 ∧ prob p [2, 1, 0] = 1 / 15 := by norm_num [p, prob]

-- The histories are newest first. Repeating the same key does not find a new key.
example : play [2, 2] [(0 : Fin 3), 1, 2] = [2, 0, 1] ∧ play [(2 : Fin 3), 2] [] = [2] := by
  decide +kernel

example : transition p [1, 2, 0] [0, 1, 2] = 1 / 2 := by
  norm_num [transition, move, Fin.sum_univ_three, p]

example : (∑ x ∈ orders (univ : Finset (Fin 3)).toList, prob p x * transition p x [2, 1, 0]) =
    1 / 15 := by
  have mem : [(2 : Fin 3), 1, 0] ∈ orders (univ : Finset (Fin 3)).toList := by
    rw [orders, List.mem_toFinset, List.mem_permutations']
    apply List.perm_of_nodup_nodup_toFinset_eq (by decide) univ.nodup_toList
    rw [toList_toFinset]; decide +kernel
  have pos (i : Fin 3) : 0 < p i := by fin_cases i <;> norm_num [p]
  rw [(stationary p pos (by norm_num [p, Fin.sum_univ_three])).2 _ mem]
  norm_num [prob, p]

-- Two distinct requests, newest first: `2` is requested before `1`. An oldest-first update would
-- give `[2, 1, 0]` instead.
example : play [1, 2] [(0 : Fin 3), 1, 2] = [1, 2, 0] := by decide +kernel

-- After two requests from `[0, 1, 2]`, only the chronological word `2, 1` reaches `[1, 2, 0]`.
example : expect p 2 [0, 1, 2] (fun u ↦ if u = [1, 2, 0] then 1 else 0) = 1 / 18 := by
  rw [MathlibExt.Probability.RecencyOrder.expect, ← Equiv.sum_comp (finTwoArrowEquiv (Fin 3)).symm,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, Fin.prod_univ_two, play, move, p]
  norm_num
