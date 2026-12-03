/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IteratedMultiplayerDilemma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for iterated multiplayer dilemmas

Counts of cooperating co-players and stage payoffs on concrete profiles, the first-round
distribution of three players who each cooperate with probability `1/2`, a history-dependent
strategy that is not memory-one, the memory-one constructor, and the public goods game.
-/

open Finset
open Domains.Biology.Ecology.IteratedMultiplayerDilemma

-- In the profile `CDC`, player `0` has one cooperating co-player and player `1` has two.
example : numCoopOthers ![true, false, true] 0 = 1 := by decide

example : numCoopOthers ![true, false, true] 1 = 2 := by decide

-- A cooperator with one cooperating co-player gets `a 1`; a defector with two gets `b 2`.
example (a b : ℕ → ℝ) : stagePayoff a b ![true, false, true] 0 = a 1 := by
  simp [stagePayoff, show numCoopOthers ![true, false, true] 0 = 1 by decide]

example (a b : ℕ → ℝ) : stagePayoff a b ![true, false, true] 1 = b 2 := by
  simp [stagePayoff, show numCoopOthers ![true, false, true] 1 = 2 by decide]

/- The strategy that cooperates with probability `1/2` after every history. -/
private noncomputable def testHalf (n : ℕ) : Strategy n where
  coop _ _ := 1 / 2
  coop_mem _ _ := ⟨by norm_num, by norm_num⟩

-- Three players who each cooperate with probability `1/2` give each first-round profile the
-- weight `1/8`.
example (x : Fin 3 → Bool) : outcomeDist (fun _ => testHalf 3) 0 x = 1 / 8 := by
  simp only [outcomeDist, histProb_zero, one_mul, profileProb, testHalf, Fin.prod_univ_three]
  rw [Fintype.sum_unique]
  split_ifs <;> norm_num

-- The round distributions are probability vectors.
example (σ : Fin 3 → Strategy 3) (t : ℕ) :
    (∀ x, 0 ≤ outcomeDist σ t x) ∧ ∑ x, outcomeDist σ t x = 1 :=
  ⟨outcomeDist_nonneg σ t, sum_outcomeDist σ t⟩

/- A strategy that depends on the round number: it cooperates in even rounds and defects in odd
rounds, so it is not memory-one. -/
private def testAlternate (n : ℕ) : Strategy n where
  coop t _ := if t % 2 = 0 then 1 else 0
  coop_mem t _ := by split_ifs <;> norm_num

-- Against it, ALLD (cooperation probability `0` after every round) is the memory-one strategy
-- with all entries `0`, whatever its first-round behaviour.
private def testAllD (n : ℕ) (i : Fin n) : Strategy n :=
  memoryOne i (fun _ _ => 0) 0 (fun _ _ _ => ⟨le_refl 0, zero_le_one⟩) ⟨le_refl 0, zero_le_one⟩

example (i : Fin 3) : IsMemoryOne i (fun _ _ => 0) (testAllD 3 i) :=
  isMemoryOne_memoryOne _ _ _ _ _

-- The alternating strategy is not memory-one: after the same last profile it cooperates in
-- round `2` and defects in round `1`.
example (i : Fin 2) (p : Bool → ℕ → ℝ) : ¬IsMemoryOne i p (testAlternate 2) := by
  intro h
  have h1 : (0 : ℝ) = p true (numCoopOthers (fun _ => true) i) := h 0 fun _ _ => true
  have h2 : (1 : ℝ) = p true (numCoopOthers (fun _ => true) i) := h 1 fun _ _ => true
  linarith

-- A player using ALLD from the second round on cooperates in no later round, whatever the
-- others do.
example (σ : Fin 3 → Strategy 3) (hσ : IsMemoryOne 0 (fun _ _ => 0) (σ 0)) (t : ℕ) :
    coopProb σ (t + 1) 0 = 0 := by
  rw [coopProb_succ_of_isMemoryOne σ hσ]
  simp

-- The linear public goods game with `c = 1`, `r = 2` and three players is a social dilemma.
example : IsSocialDilemma 3 (publicGoodsA 3 2 1) (publicGoodsB 3 2 1) :=
  isSocialDilemma_publicGoods (by norm_num) (by norm_num) (by norm_num)

-- Its payoffs: a cooperator with two cooperating co-players gets `r c - c = 1`, a defector with
-- two gets `4/3`.
example : publicGoodsA 3 2 1 2 = 1 ∧ publicGoodsB 3 2 1 2 = 4 / 3 := by
  norm_num [publicGoodsA, publicGoodsB]

-- In the profile `CDC` the total payoff is `(r - 1) c` times the two cooperators.
example : ∑ k, stagePayoff (publicGoodsA 3 2 1) (publicGoodsB 3 2 1) ![true, false, true] k =
    2 := by
  rw [sum_stagePayoff_publicGoods, show #{m | (![true, false, true] : Fin 3 → Bool) m = true} = 2
    by decide]
  norm_num

-- The co-players' total payoff when player `0` cooperates with one cooperating co-player:
-- `1 · a 1 + (3 - 1 - 1) · b 2`.
example (a b : ℕ → ℝ) :
    ∑ k ∈ univ.erase 0, stagePayoff a b ![true, false, true] k = a 1 + b 2 := by
  rw [sum_erase_stagePayoff, show numCoopOthers ![true, false, true] 0 = 1 by decide]
  norm_num
