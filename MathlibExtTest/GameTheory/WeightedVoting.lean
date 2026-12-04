/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedVoting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting

/-! ### A weightless player: `[1; 1, 0]` -/

-- Player `1` has weight zero: it is a null player and has no power.
example : IsNullPlayer (weightedGame ![1, 0] 1 (by norm_num)) 1 :=
  isNullPlayer_weightedGame rfl

example : shapleyFormula (weightedGame ![1, 0] 1 (by norm_num)) 1 = 0 :=
  shapleyFormula_weightedGame_eq_zero rfl

-- Player `0` has a veto, since player `1` alone weighs `0 < 1`.
example : IsVeto (weightedGame ![1, 0] 1 (by norm_num)) 0 :=
  (isVeto_weightedGame_iff 0).2 (by decide)

example : ¬ IsVeto (weightedGame ![1, 0] 1 (by norm_num)) 1 := by
  rw [isVeto_weightedGame_iff]
  decide

-- No coalition witnesses a pivot for the weightless player, matching its zero power.
example : ¬ ∃ S : Finset (Fin 2), 1 ∉ S ∧ ∑ j ∈ S, (![1, 0] : Fin 2 → ℕ) j < 1 ∧
    1 ≤ ∑ j ∈ S, (![1, 0] : Fin 2 → ℕ) j + (![1, 0] : Fin 2 → ℕ) 1 := by
  decide

example : ¬ 0 < shapleyFormula (weightedGame ![1, 0] 1 (by norm_num)) 1 := by
  rw [shapleyFormula_weightedGame_pos_iff_exists_coalition]
  decide

/-! ### A quota equal to the total weight: `[3; 1, 2]` -/

-- With quota equal to the total, the game is simple, only the grand coalition wins and both
-- players have a veto, so the core is nonempty.
example : IsSimple (weightedGame ![1, 2] 3 (by norm_num)) :=
  isSimple_weightedGame_iff.2 (by decide)

example (i : Fin 2) : IsVeto (weightedGame ![1, 2] 3 (by norm_num)) i := by
  rw [isVeto_weightedGame_iff]
  revert i
  decide

example : ∃ x, IsCoreAllocation (weightedGame ![1, 2] 3 (by norm_num)) x :=
  (exists_isCoreAllocation_iff (isSimple_weightedGame_iff.2 (by decide))).2
    ⟨0, (isVeto_weightedGame_iff 0).2 (by decide)⟩

-- `{1}` with weight `2` loses; player `0` is pivotal for it.
example : IsPivotal (weightedGame ![1, 2] 3 (by norm_num)) ↑({1} : Finset (Fin 2)) 0 :=
  (isPivotal_weightedGame_coe_iff _ _).2 (by decide)

-- The coalition `{1}` witnesses positive power for player `0`, with no order named.
example : 0 < shapleyFormula (weightedGame ![1, 2] 3 (by norm_num)) 0 :=
  (shapleyFormula_weightedGame_pos_iff_exists_coalition 0).2 ⟨{1}, by decide, by decide, by decide⟩

-- Player `1` is not pivotal for the empty coalition: on its own it falls short.
example : ¬ IsPivotal (weightedGame ![1, 2] 3 (by norm_num)) ↑(∅ : Finset (Fin 2)) 1 := by
  rw [isPivotal_weightedGame_coe_iff]
  decide

/-! ### A quota above the total weight: `[4; 1, 2]` -/

-- No coalition wins, so the game is zero-one and monotone but not simple.
example : ¬ IsSimple (weightedGame ![1, 2] 4 (by norm_num)) := by
  rw [isSimple_weightedGame_iff]
  decide

example : IsZeroOne (weightedGame ![1, 2] 4 (by norm_num)) := isZeroOne_weightedGame

example : Monotone (weightedGame ![1, 2] 4 (by norm_num)).charFun := monotone_weightedGame

example (i : Fin 2) : shapleyFormula (weightedGame ![1, 2] 4 (by norm_num)) i = 0 := by
  have hnot : ¬ 0 < shapleyFormula (weightedGame ![1, 2] 4 (by norm_num)) i := by
    rw [shapleyFormula_weightedGame_pos_iff]
    rintro ⟨e, -, h⟩
    have hle : ∑ j ∈ predecessors e i, (![1, 2] : Fin 2 → ℕ) j + (![1, 2] : Fin 2 → ℕ) i ≤ 3 := by
      have := sum_le_sum_of_subset (f := (![1, 2] : Fin 2 → ℕ))
        (subset_univ (insert i (predecessors e i)))
      rw [sum_insert (notMem_predecessors_self e i)] at this
      have htot : ∑ j ∈ univ, (![1, 2] : Fin 2 → ℕ) j = 3 := by decide
      rw [htot] at this
      omega
    omega
  exact le_antisymm (not_lt.mp hnot)
    (shapleyFormula_nonneg isZeroOne_weightedGame monotone_weightedGame i)

/-! ### Worth of a coalition from the weights -/

example : (weightedGame ![1, 2] 3 (by norm_num)).charFun ↑(univ : Finset (Fin 2)) = 1 := by
  rw [weightedGame_charFun_coe]
  exact ite_eq_left_iff.2 fun h => (h (by decide)).elim

example : (weightedGame ![1, 2] 3 (by norm_num)).charFun ↑({1} : Finset (Fin 2)) = 0 := by
  rw [weightedGame_charFun_coe]
  exact ite_eq_right_iff.2 fun h => absurd h (by decide)
