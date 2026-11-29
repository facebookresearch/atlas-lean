/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.Expectimax
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Expectimax dice-game examples

A fair six-sided die is a chance node with six branches of weight `1 / 6`; its
expectimax value is the mean face `7 / 2`. In the keep-or-reroll game a player
rolls, sees the face, and either keeps it or rolls once more and keeps the
second face: keeping is right exactly for faces above `7 / 2`, and the game is
worth `17 / 4`.

The same game is a finite MDP with the six faces and an absorbing done state,
actions keep and reroll, and discount `1`. By `expectimax_unfoldTree`, the
depth-two unfolding at a face is worth its finite-horizon value, the larger of
the face and `7 / 2`, and a fair roll followed by those unfoldings is worth
`17 / 4` again. Unlike the deterministic coin MDP of `ExpectimaxTests`, the
reroll branches carry chance weights `1 / 6`.

Utilities and weights are real numbers, so the values are evaluated by proof
(`norm_num`), not by `#eval`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ExpectimaxDiceTest

open Cslib.Algorithms.Lean.GameTree
open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon

/-- One roll of a fair six-sided die, paying the face value. -/
noncomputable def dieRoll : ChanceTree :=
  .chanceNode [(1 / 6, .leaf 1), (1 / 6, .leaf 2), (1 / 6, .leaf 3),
    (1 / 6, .leaf 4), (1 / 6, .leaf 5), (1 / 6, .leaf 6)]

/-- A fair die is a well-formed chance node: six weights `1 / 6`, summing to `1`. -/
theorem dieRoll_wellFormed : dieRoll.WellFormed := by
  unfold dieRoll
  refine ChanceTree.WellFormed.chanceNode ?_ ?_ ?_
  · intro pt h
    fin_cases h <;> change (0 : ℝ) ≤ 1 / 6 <;> norm_num
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  · intro pt h
    fin_cases h <;> exact ChanceTree.WellFormed.leaf _

/-- The fair die is worth its mean face. -/
theorem expectimax_dieRoll : expectimax dieRoll = 7 / 2 := by
  have h : expectimax dieRoll = 1 / 6 * 1 +
      (1 / 6 * 2 + (1 / 6 * 3 + (1 / 6 * 4 + (1 / 6 * 5 + (1 / 6 * 6 + 0))))) := rfl
  rw [h]
  norm_num

/-- After seeing `face`, keep it or roll once more and keep the new face. -/
noncomputable def keepOrReroll (face : ℝ) : ChanceTree :=
  .maxNode [.leaf face, dieRoll]

/-- Keeping beats rerolling exactly when the face is above `7 / 2`. -/
theorem expectimax_keepOrReroll (face : ℝ) :
    expectimax (keepOrReroll face) = max face (7 / 2) := by
  have h : expectimax (keepOrReroll face) = max face (expectimax dieRoll) := rfl
  rw [h, expectimax_dieRoll]

/-- The keep-or-reroll game: a fair roll, then the keep-or-reroll decision. -/
noncomputable def keepOrRerollGame : ChanceTree :=
  .chanceNode [(1 / 6, keepOrReroll 1), (1 / 6, keepOrReroll 2), (1 / 6, keepOrReroll 3),
    (1 / 6, keepOrReroll 4), (1 / 6, keepOrReroll 5), (1 / 6, keepOrReroll 6)]

private theorem dice_a_keepOrReroll_wellFormed (face : ℝ) :
    (keepOrReroll face).WellFormed := by
  unfold keepOrReroll
  refine ChanceTree.WellFormed.maxNode (by simp) ?_
  intro t ht
  fin_cases ht
  · exact ChanceTree.WellFormed.leaf _
  · exact dieRoll_wellFormed

/-- The game is a well-formed tree: its chance weights are probability laws. -/
theorem keepOrRerollGame_wellFormed : keepOrRerollGame.WellFormed := by
  unfold keepOrRerollGame
  refine ChanceTree.WellFormed.chanceNode ?_ ?_ ?_
  · intro pt h
    fin_cases h <;> change (0 : ℝ) ≤ 1 / 6 <;> norm_num
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  · intro pt h
    fin_cases h <;> exact dice_a_keepOrReroll_wellFormed _

private theorem dice_a_dieRoll_isMaxChance : dieRoll.IsMaxChance := by
  unfold dieRoll
  refine ChanceTree.IsMaxChance.chanceNode ?_
  intro pt h
  fin_cases h <;> exact ChanceTree.IsMaxChance.leaf _

private theorem dice_a_keepOrReroll_isMaxChance (face : ℝ) :
    (keepOrReroll face).IsMaxChance := by
  unfold keepOrReroll
  refine ChanceTree.IsMaxChance.maxNode ?_
  intro t ht
  fin_cases ht
  · exact ChanceTree.IsMaxChance.leaf _
  · exact dice_a_dieRoll_isMaxChance

/-- The game has no opponent node. -/
theorem keepOrRerollGame_isMaxChance : keepOrRerollGame.IsMaxChance := by
  unfold keepOrRerollGame
  refine ChanceTree.IsMaxChance.chanceNode ?_
  intro pt h
  fin_cases h <;> exact dice_a_keepOrReroll_isMaxChance _

/-- The keep-or-reroll game is worth `17 / 4`: keep `4`, `5` and `6`, reroll `1`, `2` and `3`. -/
theorem expectimax_keepOrRerollGame : expectimax keepOrRerollGame = 17 / 4 := by
  have h : expectimax keepOrRerollGame = 1 / 6 * expectimax (keepOrReroll 1) +
      (1 / 6 * expectimax (keepOrReroll 2) + (1 / 6 * expectimax (keepOrReroll 3) +
      (1 / 6 * expectimax (keepOrReroll 4) + (1 / 6 * expectimax (keepOrReroll 5) +
      (1 / 6 * expectimax (keepOrReroll 6) + 0))))) := rfl
  rw [h]
  simp only [expectimax_keepOrReroll]
  norm_num

/-- The keep-or-reroll game as an MDP. States `0, …, 5` show the faces `1, …, 6`
and state `6` is done. Action `0` keeps the face: reward the face value, then done.
Action `1` rerolls: reward `0`, then each face with probability `1 / 6`. The done
state pays nothing and stays done. -/
noncomputable def diceMDP : MDP (Fin 7) (Fin 2) ℝ where
  reward := fun s a => if s = 6 then 0 else if a = 0 then ((s : ℕ) : ℝ) + 1 else 0
  prob := fun s a s' =>
    if s = 6 ∨ a = 0 then (if s' = 6 then 1 else 0) else (if s' = 6 then 0 else 1 / 6)

theorem diceMDP_stochastic : diceMDP.Stochastic := by
  unfold MDP.Stochastic
  constructor
  · intro s a s'
    simp only [diceMDP]
    split_ifs with h1 h2 h3 <;> norm_num
  · intro s a
    simp only [diceMDP]
    by_cases h : s = 6 ∨ a = 0
    · simp [h, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [h, ite_false]
      have hlast : Fin.last 6 = (6 : Fin 7) := rfl
      have hne : ∀ i : Fin 6, i.castSucc ≠ (6 : Fin 7) := by
        intro i
        rw [← hlast]
        exact Fin.castSucc_ne_last i
      have hsum := Fin.sum_univ_castSucc
        (fun s' : Fin 7 => if s' = 6 then (0 : ℝ) else 1 / 6)
      rw [hsum]
      simp [hlast, hne]

/-- With one step left, every face is kept. -/
theorem finiteHorizonValue_diceMDP_one (s : Fin 7) :
    finiteHorizonValue diceMDP 1 1 s = if s = 6 then 0 else ((s : ℕ) : ℝ) + 1 := by
  have hsucc := finiteHorizonValue_succ diceMDP (1 : ℝ) 0
  have hzero := finiteHorizonValue_zero diceMDP (1 : ℝ)
  have h2 : finiteHorizonValue diceMDP 1 1 =
      bellman diceMDP 1 (finiteHorizonValue diceMDP 1 0) := hsucc
  rw [h2, hzero]
  simp only [bellman]
  unfold qValue
  simp only [diceMDP, mul_zero, Finset.sum_const_zero,
    add_zero]
  by_cases hs : s = 6
  · simp [hs]
  · simp [hs]
    apply le_antisymm
    · apply Finset.sup'_le
      intro a _
      fin_cases a
      · simp
      · simp
        positivity
    · simp

/-- With two steps left, a face is worth the larger of its value and `7 / 2`. -/
theorem finiteHorizonValue_diceMDP_two (i : Fin 6) :
    finiteHorizonValue diceMDP 1 2 i.castSucc = max (((i : ℕ) : ℝ) + 1) (7 / 2) := by
  have hsucc := finiteHorizonValue_succ diceMDP (1 : ℝ) 1
  have h2 : finiteHorizonValue diceMDP 1 2 =
      bellman diceMDP 1 (finiteHorizonValue diceMDP 1 1) := hsucc
  rw [h2]
  simp only [bellman]
  unfold qValue
  simp only [finiteHorizonValue_diceMDP_one]
  simp only [diceMDP]
  have hlast : Fin.last 6 = (6 : Fin 7) := rfl
  have hne : i.castSucc ≠ (6 : Fin 7) := by
    rw [← hlast]
    exact Fin.castSucc_ne_last i
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    fin_cases a
    · simp [hne]
      apply Or.inl
      apply Finset.sum_nonpos
      intro x _
      by_cases hx : x = 6
      · simp [hx]
      · simp [hx]
    · simp [hne]
      apply Or.inr
      have hS : (∑ x : Fin 7, if x = 6 then (0 : ℝ)
          else if x = 6 then (0 : ℝ)
          else 6⁻¹ * (↑↑x + 1)) = 7 / 2 := by
        rw [Fin.sum_univ_seven]
        simp
        norm_num
      exact le_of_eq hS
  · set f : Fin 2 → ℝ := fun a =>
        (if i.castSucc = 6 then (0 : ℝ)
          else if a = 0 then ((i.castSucc : ℕ) : ℝ) + 1 else 0) +
        1 * ∑ s' : Fin 7, (if i.castSucc = 6 ∨ a = 0 then
          (if s' = 6 then (1 : ℝ) else 0)
          else (if s' = 6 then (0 : ℝ) else 1 / 6)) *
        (if s' = 6 then (0 : ℝ) else ((s' : ℕ) : ℝ) + 1) with hf
    apply max_le
    · have hle0 := Finset.le_sup' f
        (Finset.mem_univ (0 : Fin 2))
      have hS0 : (∑ s' : Fin 7, (if i.castSucc = 6 ∨ True then
          (if s' = 6 then (1 : ℝ) else 0)
          else (if s' = 6 then (0 : ℝ) else 1 / 6)) *
        (if s' = 6 then (0 : ℝ) else ((s' : ℕ) : ℝ) + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro s' _
        by_cases hs' : s' = 6
        · simp [hs']
        · simp [hs']
      have hf0 : f 0 = ((i : ℕ) : ℝ) + 1 := by
        simp only [hf]
        rw [hS0]
        simp [hne]
      rw [hf0] at hle0
      exact hle0
    · have hle1 := Finset.le_sup' f
        (Finset.mem_univ (1 : Fin 2))
      have hS1 : (∑ s' : Fin 7, (if i.castSucc = 6 ∨
          (1 : Fin 2) = 0 then (if s' = 6 then (1 : ℝ) else 0)
          else (if s' = 6 then (0 : ℝ) else 1 / 6)) *
        (if s' = 6 then (0 : ℝ) else ((s' : ℕ) : ℝ) + 1)) = 7 / 2 := by
        simp [hne]
        rw [Fin.sum_univ_seven]
        simp
        norm_num
      have hf1 : f 1 = 7 / 2 := by
        simp only [hf]
        rw [hS1]
        simp [hne]
      rw [hf1] at hle1
      exact hle1

/-- The bridge on the dice MDP: the depth-two unfolding at a face has the same value. -/
example (i : Fin 6) :
    expectimax (unfoldTree diceMDP 1 2 i.castSucc) = max (((i : ℕ) : ℝ) + 1) (7 / 2) := by
  rw [expectimax_unfoldTree]
  exact finiteHorizonValue_diceMDP_two i

/-- The dice MDP unfolds to well-formed trees. -/
example (k : ℕ) (s : Fin 7) : (unfoldTree diceMDP 1 k s).WellFormed :=
  unfoldTree_wellFormed diceMDP 1 diceMDP_stochastic k s

/-- A fair roll followed by the depth-two unfoldings is worth `17 / 4`, the value of
`keepOrRerollGame`. -/
theorem expectimax_roll_unfoldTree :
    expectimax (.chanceNode ((List.finRange 6).map fun i =>
      ((1 / 6 : ℝ), unfoldTree diceMDP 1 2 i.castSucc))) = 17 / 4 := by
  simp only [expectimax_chanceNode]
  rw [expectimaxChance_map]
  simp only [expectimax_unfoldTree,
    finiteHorizonValue_diceMDP_two]
  rw [← Fin.sum_univ_def]
  rw [Fin.sum_univ_six]
  simp
  norm_num

#print axioms expectimax_dieRoll
#print axioms expectimax_keepOrRerollGame
#print axioms finiteHorizonValue_diceMDP_two
#print axioms expectimax_roll_unfoldTree

end Cslib.Algorithms.Lean.ExpectimaxDiceTest
