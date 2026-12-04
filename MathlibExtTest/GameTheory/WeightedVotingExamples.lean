/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedVotingExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ApproximateCore
open MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting
open MathlibExt.GameTheory.WeightedVotingExamples

/-! ### `[3; 2, 1, 1]` -/

-- The game is the weighted game of its weights and quota, not a separate table.
example : vetoGame = weightedGame ![2, 1, 1] 3 (by norm_num) := rfl

-- The computed power vector is efficient: it adds up to the grand coalition's worth `1`.
example : ∑ i, shapleyFormula vetoGame i = 1 := by
  rw [shapleyFormula_vetoGame, Fin.sum_univ_three]
  norm_num

-- Mistake: power is not the vote share. `A` has half the votes but two thirds of the power.
example : shapleyFormula vetoGame 0 ≠ 2 / 4 := by
  rw [shapleyFormula_vetoGame]
  norm_num

-- Mistake: `BC` has two of the four votes but loses.
example : vetoGame.charFun ↑({1, 2} : Finset (Fin 3)) ≠ 1 := by
  rw [vetoGame_charFun_BC]
  norm_num

-- Each of the six orders has exactly one pivot, from the public pivot table.
example : IsPivotal vetoGame ↑(predecessors orderABC 1) 1 ∧
    ¬ IsPivotal vetoGame ↑(predecessors orderABC 0) 0 :=
  ⟨(pivot_orderABC 1).2 rfl, fun h => absurd ((pivot_orderABC 0).1 h) (by decide)⟩

example : IsPivotal vetoGame ↑(predecessors orderACB 2) 2 ∧
    ¬ IsPivotal vetoGame ↑(predecessors orderACB 1) 1 :=
  ⟨(pivot_orderACB 2).2 rfl, fun h => absurd ((pivot_orderACB 1).1 h) (by decide)⟩

-- `B` is pivotal in some order, so its power is positive although `B` has no veto.
example : 0 < shapleyFormula vetoGame 1 :=
  (shapleyFormula_pos_iff isSimple_vetoGame.zeroOne
    (by rw [vetoGame]; exact monotone_weightedGame) 1).2 ⟨orderABC, (pivot_orderABC 1).2 rfl⟩

example : ¬ IsVeto vetoGame 1 := fun h => absurd ((isVeto_vetoGame_iff 1).1 h) (by decide)

-- The core is `(1, 0, 0)`, and the equal split is rejected.
example : IsCoreAllocation vetoGame ![1, 0, 0] := (isCoreAllocation_vetoGame_iff _).2 rfl

example : ¬ IsCoreAllocation vetoGame ![1 / 3, 1 / 3, 1 / 3] := fun h => by
  have := congrFun ((isCoreAllocation_vetoGame_iff _).1 h) 0
  norm_num at this

example : ¬ IsCoreAllocation vetoGame (shapleyFormula vetoGame) :=
  not_isCoreAllocation_shapleyFormula_vetoGame

/-! ### `[2; 1, 1, 1]` -/

example : majorityGame = weightedGame ![1, 1, 1] 2 (by norm_num) := rfl

-- A bare vote count is not power: `[3; 2, 2, 1]` is the same game as `[2; 1, 1, 1]`, so the
-- player with one vote of five has power `1/3`.
private theorem weighted221_eq : weightedGame ![2, 2, 1] 3 (by norm_num) = majorityGame := by
  ext S
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  rw [majorityGame, weightedGame_charFun_coe, weightedGame_charFun_coe]
  have key : ∀ T : Finset (Fin 3), 3 ≤ ∑ i ∈ T, (![2, 2, 1] : Fin 3 → ℕ) i ↔
      2 ≤ ∑ i ∈ T, (![1, 1, 1] : Fin 3 → ℕ) i := by decide
  exact if_congr (key T) rfl rfl

example : shapleyFormula (weightedGame ![2, 2, 1] 3 (by norm_num)) 2 = 1 / 3 := by
  rw [weighted221_eq, shapleyFormula_majorityGame]

-- The equal split is not in the core: any pair is paid `2/3 < 1`.
example : ¬ IsCoreAllocation majorityGame ![1 / 3, 1 / 3, 1 / 3] := fun h => by
  have := h.2 {0, 1}
  rw [majorityGame_charFun_pairs.1] at this
  norm_num at this

-- The half-pair weights cover each player exactly once and beat the grand coalition.
example : (∑ S : Finset (Fin 3), halfPairWeights S * majorityGame.charFun ↑S) >
    majorityGame.charFun Set.univ := by
  rw [sum_halfPairWeights_mul_majorityGame, ← coe_univ, majorityGame_charFun]
  norm_num

-- Mistake: weights `1` on every pair are not balanced, since each player is covered twice.
example : ¬ IsBalancedWeights fun S : Finset (Fin 3) => if S.card = 2 then (1 : ℝ) else 0 :=
  fun h => by
    have := h.coverage 0
    rw [← sum_filter, sum_const] at this
    have hc : ((univ.filter ((0 : Fin 3) ∈ ·)).filter fun S : Finset (Fin 3) => S.card = 2).card
      = 2 := by decide
    rw [hc] at this
    norm_num at this

example : ¬ ∃ x, IsCoreAllocation majorityGame x := not_exists_isCoreAllocation_majorityGame

-- The same empty core through the simple-game corollary: no player has a veto.
example : ¬ ∃ x, IsCoreAllocation majorityGame x := by
  rw [exists_isCoreAllocation_iff isSimple_majorityGame]
  exact fun ⟨i, hi⟩ => not_isVeto_majorityGame i hi

-- Conversely, the veto player of `[3; 2, 1, 1]` makes its core nonempty.
example : ∃ x, IsCoreAllocation vetoGame x :=
  (exists_isCoreAllocation_iff isSimple_vetoGame).2 ⟨0, (isVeto_vetoGame_iff 0).2 rfl⟩

example : ¬ IsBalanced majorityGame := not_isBalanced_majorityGame
