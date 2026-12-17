/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedVotingVariants
import MathlibExt.GameTheory.WeightedVotingExamples
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ApproximateCore
open MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting
open MathlibExt.GameTheory.WeightedVotingExamples
open MathlibExt.GameTheory.WeightedVotingVariants

/-! ### `[4; 2, 2, 1]` -/

-- The game is the weighted game of its weights and quota.
example : smallVoterGame = weightedGame ![2, 2, 1] 4 (by norm_num) := rfl

-- Only `AB` and `ABC` win; `AC` and `BC` (weight `3`) lose.
example : smallVoterGame.charFun ↑({0, 1} : Finset (Fin 3)) = 1 ∧
    smallVoterGame.charFun ↑({0, 2} : Finset (Fin 3)) = 0 ∧
    smallVoterGame.charFun ↑({1, 2} : Finset (Fin 3)) = 0 := by
  simp only [smallVoterGame_charFun]
  refine ⟨?_, ?_, ?_⟩ <;> simp (config := { decide := true })

-- The quota is attainable and the powerless voter holds a positive weight.
example : 4 ≤ ∑ j, (![2, 2, 1] : Fin 3 → ℕ) j ∧
    0 < (![2, 2, 1] : Fin 3 → ℕ) 2 ∧ shapleyFormula smallVoterGame 2 = 0 :=
  ⟨by decide +kernel, by decide +kernel, shapleyFormula_smallVoterGame_two⟩

-- An unreachable quota no longer qualifies as a witness.
example : ¬ 4 ≤ ∑ j, (![1, 1, 1] : Fin 3 → ℕ) j := by decide +kernel

example : ∃ (w : Fin 3 → ℕ) (q : ℕ) (hq : 0 < q) (i : Fin 3),
    q ≤ ∑ j, w j ∧ 0 < w i ∧ shapleyFormula (weightedGame w q hq) i = 0 :=
  exists_pos_weight_shapleyFormula_eq_zero

-- In each order, the later of the two weight-2 players is pivotal.
example (e : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (i : Fin 3) :
    IsPivotal smallVoterGame ↑(predecessors e i) i ↔
      (i = 0 ∧ e.symm 1 < e.symm 0) ∨ (i = 1 ∧ e.symm 0 < e.symm 1) := by
  rw [smallVoterGame, isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self e i)]
  revert e i
  decide +kernel

-- The power vector is efficient.
example : ∑ i, shapleyFormula smallVoterGame i = 1 := by
  rw [shapleyFormula_smallVoterGame, Fin.sum_univ_three]
  norm_num

-- Mistake: a vote count is not power. `C` holds one of five votes and has power `0`.
example : (![2, 2, 1] : Fin 3 → ℕ) 2 = 1 ∧ shapleyFormula smallVoterGame 2 = 0 :=
  ⟨rfl, shapleyFormula_smallVoterGame_two⟩

-- The null-player route agrees with the swing route.
example : shapleyFormula smallVoterGame 2 = 0 :=
  shapleyFormula_satisfiesNullPlayerAxiom _ _ isNullPlayer_smallVoterGame_two

-- `C`'s zero power comes from the game, not from a zero weight: `C`'s weight is positive.
example : (![2, 2, 1] : Fin 3 → ℕ) 2 ≠ 0 := by decide

-- Neither `A` nor `B` is null: each has positive power.
example : 0 < shapleyFormula smallVoterGame 0 ∧ 0 < shapleyFormula smallVoterGame 1 := by
  rw [shapleyFormula_smallVoterGame]
  norm_num

/-! ### `[3; 3, 1, 1]` -/

example : dictatorGame = weightedGame ![3, 1, 1] 3 (by norm_num) := rfl

-- `BC` still loses, and now `A` wins alone.
example : dictatorGame.charFun ↑({1, 2} : Finset (Fin 3)) = 0 ∧
    dictatorGame.charFun ↑({0} : Finset (Fin 3)) = 1 := by
  simp only [dictatorGame_charFun]
  refine ⟨?_, ?_⟩ <;> simp (config := { decide := true })

-- Compared with `[3; 2, 1, 1]`, `A` alone now wins, and the powers of `B` and `C` fall to `0`.
example : vetoGame.charFun ↑({0} : Finset (Fin 3)) = 0 ∧
    dictatorGame.charFun ↑({0} : Finset (Fin 3)) = 1 := by
  simp only [vetoGame_charFun, dictatorGame_charFun]
  refine ⟨?_, ?_⟩ <;> simp (config := { decide := true })

example : shapleyFormula vetoGame 1 = 1 / 6 ∧ shapleyFormula dictatorGame 1 = 0 := by
  rw [shapleyFormula_vetoGame, shapleyFormula_dictatorGame]
  norm_num

-- `B` is a null player, so the null-player axiom gives the same zero power.
example : shapleyFormula dictatorGame 1 = 0 :=
  shapleyFormula_satisfiesNullPlayerAxiom _ _ (isNullPlayer_dictatorGame (by decide))

-- The core is unchanged, `(1, 0, 0)`, but now it contains the Shapley allocation, while the
-- Shapley allocation of `[3; 2, 1, 1]` is outside the same one-point core.
example : IsCoreAllocation dictatorGame ![1, 0, 0] ∧ IsCoreAllocation vetoGame ![1, 0, 0] :=
  ⟨(isCoreAllocation_dictatorGame_iff _).2 rfl, (isCoreAllocation_vetoGame_iff _).2 rfl⟩

example : IsCoreAllocation dictatorGame (shapleyFormula dictatorGame) ∧
    ¬ IsCoreAllocation vetoGame (shapleyFormula vetoGame) :=
  ⟨(isCoreAllocation_dictatorGame_iff _).2 shapleyFormula_dictatorGame,
    not_isCoreAllocation_shapleyFormula_vetoGame⟩

-- The equal split is rejected.
example : ¬ IsCoreAllocation dictatorGame ![1 / 3, 1 / 3, 1 / 3] := by
  rw [isCoreAllocation_dictatorGame_iff]
  intro h
  have := congrFun h 0
  norm_num at this

-- Winning is the same as containing the dictator.
example : IsWinning dictatorGame ↑({0, 2} : Finset (Fin 3)) ∧
    ¬ IsWinning dictatorGame ↑({1, 2} : Finset (Fin 3)) := by
  simp only [IsWinning, dictatorGame_charFun]
  simp (config := { decide := true })

/-! ### Further checks on `[3; 2, 1, 1]` and `[2; 1, 1, 1]` -/

-- The coalition `AB` improves on the Shapley allocation `(2/3, 1/6, 1/6)` of `[3; 2, 1, 1]` with
-- the exact division `(3/4, 1/4)` of its worth `1`: both members gain.
example : (3 / 4 : ℝ) + 1 / 4 = vetoGame.charFun ↑({0, 1} : Finset (Fin 3)) ∧
    shapleyFormula vetoGame 0 < 3 / 4 ∧ shapleyFormula vetoGame 1 < 1 / 4 := by
  have hAB : vetoGame.charFun ↑({0, 1} : Finset (Fin 3)) = 1 := by
    rw [vetoGame_charFun]
    simp (config := { decide := true })
  rw [hAB, shapleyFormula_vetoGame]
  norm_num

-- The empty core of `[2; 1, 1, 1]` from three constraints alone: adding `x(S) ≥ 1` over the three
-- pairs gives `2 x(N) ≥ 3`, against `x(N) = 1`.
example (x : Fin 3 → ℝ) : ¬ IsCoreAllocation majorityGame x := by
  rintro ⟨hsum, hS⟩
  have hpair : ∀ S : Finset (Fin 3), S.card = 2 → majorityGame.charFun ↑S = 1 := fun S hS => by
    rw [majorityGame_charFun, hS]
    simp
  have h01 := hpair {0, 1} (by decide)
  have h02 := hpair {0, 2} (by decide)
  have h12 := hpair {1, 2} (by decide)
  have a := hS {0, 1}
  have b := hS {0, 2}
  have c := hS {1, 2}
  rw [h01, sum_pair (by decide)] at a
  rw [h02, sum_pair (by decide)] at b
  rw [h12, sum_pair (by decide)] at c
  rw [Fin.sum_univ_three, ← coe_univ, majorityGame_charFun] at hsum
  norm_num at hsum
  linarith

-- Integral balanced weights, i.e. partitions, never exceed `v(N)` in `[2; 1, 1, 1]`: a partition of
-- three players has at most one block of two or more. A fractional family is needed to detect the
-- empty core; the half-pair weights are one such family, and the next example is another.
example (w : Finset (Fin 3) → ℝ) (hw : IsIntegralBalancedWeights w) :
    ∑ S : Finset (Fin 3), w S * majorityGame.charFun ↑S ≤ majorityGame.charFun Set.univ := by
  have hN : majorityGame.charFun Set.univ = 1 := by
    rw [← coe_univ, majorityGame_charFun]
    simp
  -- Each player lies in coalitions of total weight `1`, so the weighted sizes add up to `3`.
  have hsize : ∑ S : Finset (Fin 3), w S * S.card = 3 := by
    have h1 : ∀ S : Finset (Fin 3), w S * S.card = ∑ i, if i ∈ S then w S else 0 := by
      intro S
      rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul, mul_comm]
    have h2 : ∀ i : Fin 3, ∑ S : Finset (Fin 3), (if i ∈ S then w S else 0) = 1 := by
      intro i
      rw [← sum_filter]
      exact hw.coverage i
    rw [sum_congr rfl fun S _ => h1 S, sum_comm, sum_congr rfl fun i _ => h2 i]
    simp
  -- A winning coalition is worth at most half its size.
  have hhalf : ∀ S : Finset (Fin 3), majorityGame.charFun ↑S ≤ S.card / 2 := by
    intro S
    rw [majorityGame_charFun]
    split_ifs with h
    · rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 1 * 2 ≤ S.card)
    · positivity
  have hle : ∑ S : Finset (Fin 3), w S * majorityGame.charFun ↑S ≤ 3 / 2 := by
    calc ∑ S : Finset (Fin 3), w S * majorityGame.charFun ↑S
        ≤ ∑ S : Finset (Fin 3), w S * (S.card / 2) :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hhalf S) (hw.nonneg S)
      _ = 3 / 2 := by
          rw [← hsize, sum_div]
          exact sum_congr rfl fun S _ => by ring
  -- With zero-one weights and worths the sum counts coalitions, so it is a natural number.
  have hterm : ∀ S : Finset (Fin 3), w S * majorityGame.charFun ↑S =
      if w S = 1 ∧ 2 ≤ S.card then 1 else 0 := by
    intro S
    rw [majorityGame_charFun]
    rcases hw.zeroOrOne S with h | h <;> by_cases hc : 2 ≤ S.card <;> simp [h, hc]
  rw [sum_congr rfl fun S _ => hterm S, sum_boole] at hle ⊢
  rw [hN]
  have : (univ.filter fun S : Finset (Fin 3) => w S = 1 ∧ 2 ≤ S.card).card ≤ 1 := by
    have : ((univ.filter fun S : Finset (Fin 3) => w S = 1 ∧ 2 ≤ S.card).card : ℝ) < 2 := by
      linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  exact_mod_cast this

-- Another fractional certificate: weight `1/4` on each pair and `1/2` on the grand coalition. Each
-- player lies in two pairs and the grand coalition, `1/4 + 1/4 + 1/2 = 1`, and the weighted worth
-- is `3/4 + 1/2 = 5/4 > 1`.
example : ¬ IsBalanced majorityGame := by
  let w : Finset (Fin 3) → ℝ := fun S =>
    if S.card = 2 then 1 / 4 else if S.card = 3 then 1 / 2 else 0
  have hw : IsBalancedWeights w := by
    refine ⟨by simp [w], fun S => by simp only [w]; split_ifs <;> norm_num, fun j => ?_⟩
    have h2 : ((univ.filter (j ∈ ·)).filter fun S : Finset (Fin 3) => S.card = 2).card = 2 := by
      revert j
      decide
    have h3 : ((univ.filter (j ∈ ·)).filter fun S : Finset (Fin 3) => S.card = 3).card = 1 := by
      revert j
      decide
    have hsplit : ∀ S : Finset (Fin 3), w S =
        (if S.card = 2 then 1 / 4 else 0) + (if S.card = 3 then 1 / 2 else 0) := by
      intro S
      simp only [w]
      split_ifs <;> first | omega | norm_num
    rw [sum_congr rfl fun S _ => hsplit S, sum_add_distrib, ← sum_filter, ← sum_filter,
      sum_const, sum_const, h2, h3]
    norm_num
  have hgap : ∑ S : Finset (Fin 3), w S * majorityGame.charFun ↑S = 5 / 4 := by
    have hterm (S : Finset (Fin 3)) : w S * majorityGame.charFun ↑S =
        (if S.card = 2 then 1 / 4 else 0) + (if S.card = 3 then 1 / 2 else 0) := by
      rw [majorityGame_charFun]
      simp only [w]
      split_ifs <;> first | omega | norm_num
    have h2 : (univ.filter fun S : Finset (Fin 3) => S.card = 2).card = 3 := by decide
    have h3 : (univ.filter fun S : Finset (Fin 3) => S.card = 3).card = 1 := by decide
    rw [sum_congr rfl fun S _ => hterm S, sum_add_distrib, ← sum_filter, ← sum_filter,
      sum_const, sum_const, h2, h3]
    norm_num
  intro h
  have := (isBalanced_iff_forall_isBalancedWeights _).1 h w hw
  rw [hgap, ← coe_univ, majorityGame_charFun] at this
  norm_num at this
