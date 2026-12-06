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

/-! ### The six orders of three players

An order maps each position to the player in it. `ofPerm σ` puts the players `σ 0, σ 1, σ 2` in
positions `0, 1, 2`. -/

private abbrev Order3 : Type := Fin (Fintype.card (Fin 3)) ≃ Fin 3

private def ofPerm (σ : Equiv.Perm (Fin 3)) : Order3 := (finCongr (Fintype.card_fin 3)).trans σ

private def orderABC : Order3 := ofPerm (Equiv.refl _)
private def orderACB : Order3 := ofPerm (Equiv.swap 1 2)
private def orderBAC : Order3 := ofPerm (Equiv.swap 0 1)
private def orderBCA : Order3 := ofPerm ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
private def orderCAB : Order3 := ofPerm ((Equiv.swap 0 1).trans (Equiv.swap 1 2))
private def orderCBA : Order3 := ofPerm (Equiv.swap 0 2)

-- The six orders place the players as their names say, and they are all the orders.
example :
    (orderABC 0, orderABC 1, orderABC 2) = (0, 1, 2) ∧
    (orderACB 0, orderACB 1, orderACB 2) = (0, 2, 1) ∧
    (orderBAC 0, orderBAC 1, orderBAC 2) = (1, 0, 2) ∧
    (orderBCA 0, orderBCA 1, orderBCA 2) = (1, 2, 0) ∧
    (orderCAB 0, orderCAB 1, orderCAB 2) = (2, 0, 1) ∧
    (orderCBA 0, orderCBA 1, orderCBA 2) = (2, 1, 0) := by
  decide

example : (univ : Finset Order3) =
    {orderABC, orderACB, orderBAC, orderBCA, orderCAB, orderCBA} := by
  decide

/-! ### `[3; 2, 1, 1]` -/

-- The game is the weighted game of its weights and quota, not a separate table.
example : vetoGame = weightedGame ![2, 1, 1] 3 (by norm_num) := rfl

-- `AB` and `AC` win; `BC` has two of the four votes but loses.
example : vetoGame.charFun ↑({0, 1} : Finset (Fin 3)) = 1 ∧
    vetoGame.charFun ↑({0, 2} : Finset (Fin 3)) = 1 ∧
    vetoGame.charFun ↑({1, 2} : Finset (Fin 3)) = 0 := by
  simp only [vetoGame_charFun]
  refine ⟨?_, ?_, ?_⟩ <;> simp (config := { decide := true })

-- The pivot table, from `isPivotal_vetoGame_iff`: in the orders `ABC, ACB, BAC, BCA, CAB, CBA` the
-- pivotal players are `B, C, A, A, A, A`, one per order.
example (i : Fin 3) : IsPivotal vetoGame ↑(predecessors orderABC i) i ↔ i = 1 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

example (i : Fin 3) : IsPivotal vetoGame ↑(predecessors orderACB i) i ↔ i = 2 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

example (i : Fin 3) : IsPivotal vetoGame ↑(predecessors orderBAC i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

example (i : Fin 3) : IsPivotal vetoGame ↑(predecessors orderBCA i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

example (i : Fin 3) : IsPivotal vetoGame ↑(predecessors orderCAB i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

example (i : Fin 3) : IsPivotal vetoGame ↑(predecessors orderCBA i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

-- Mistake: in the order `ABC`, the first player `A` is not pivotal.
example : ¬ IsPivotal vetoGame ↑(predecessors orderABC 0) 0 := by
  rw [isPivotal_vetoGame_iff]
  decide

-- The computed power vector is efficient: it adds up to the grand coalition's worth `1`.
example : ∑ i, shapleyFormula vetoGame i = 1 := by
  rw [shapleyFormula_vetoGame, Fin.sum_univ_three]
  norm_num

-- Mistake: power is not the vote share. `A` has half the votes but two thirds of the power.
example : shapleyFormula vetoGame 0 ≠ 2 / 4 := by
  rw [shapleyFormula_vetoGame]
  norm_num

-- `B` is pivotal in some order, so its power is positive although `B` has no veto.
example : 0 < shapleyFormula vetoGame 1 :=
  (shapleyFormula_pos_iff isSimple_vetoGame.zeroOne
    (by rw [vetoGame]; exact monotone_weightedGame) 1).2
    ⟨orderABC, (isPivotal_vetoGame_iff _ _).2 (by decide)⟩

example : ¬ IsVeto vetoGame 1 := fun h => absurd ((isVeto_vetoGame_iff 1).1 h) (by decide)

-- The core is `(1, 0, 0)`, and the equal split is rejected.
example : IsCoreAllocation vetoGame ![1, 0, 0] := (isCoreAllocation_vetoGame_iff _).2 rfl

example : ¬ IsCoreAllocation vetoGame ![1 / 3, 1 / 3, 1 / 3] := fun h => by
  have := congrFun ((isCoreAllocation_vetoGame_iff _).1 h) 0
  norm_num at this

-- The rejection of the Shapley allocation is strict: `AB` is paid `5/6 < 1`.
example : ∑ i ∈ ({0, 1} : Finset (Fin 3)), shapleyFormula vetoGame i = 5 / 6 := by
  rw [shapleyFormula_vetoGame, sum_pair (by decide)]
  norm_num

example : ¬ IsCoreAllocation vetoGame (shapleyFormula vetoGame) :=
  not_isCoreAllocation_shapleyFormula_vetoGame

/-! ### `[2; 1, 1, 1]` -/

example : majorityGame = weightedGame ![1, 1, 1] 2 (by norm_num) := rfl

-- All three pairs win and single players lose.
example : majorityGame.charFun ↑({0, 1} : Finset (Fin 3)) = 1 ∧
    majorityGame.charFun ↑({0, 2} : Finset (Fin 3)) = 1 ∧
    majorityGame.charFun ↑({1, 2} : Finset (Fin 3)) = 1 := by
  simp only [majorityGame_charFun]
  refine ⟨?_, ?_, ?_⟩ <;> simp (config := { decide := true })

example (i : Fin 3) : majorityGame.charFun ↑({i} : Finset (Fin 3)) = 0 := by
  rw [majorityGame_charFun]
  simp

-- In the order `CAB` the second arrival `A` is the pivot.
example (i : Fin 3) : IsPivotal majorityGame ↑(predecessors orderCAB i) i ↔ i = 0 := by
  rw [isPivotal_majorityGame_iff]
  revert i
  decide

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
  rw [majorityGame_charFun] at this
  norm_num [sum_pair] at this

-- The half-pair weights cover each player exactly once and beat the grand coalition strictly.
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
