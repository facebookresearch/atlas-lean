/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IteratedGameMeanDistribution
import Domains.Biology.Ecology.IteratedMultiplayerDilemma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for iterated multiplayer dilemmas

Counts of cooperating co-players and stage payoffs on concrete profiles, the first-round
distribution of three players who each cooperate with probability `1/2`, a history-dependent
strategy that is not memory-one, the memory-one constructor, and the public goods game. For two
players the round distributions are those of the two-player model
`Domains.Biology.Ecology.IteratedGameMeanDistribution`, read through the outcome of each profile.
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

/-! ### Two players: the two-player model of `IteratedGameMeanDistribution` -/

open Domains.Biology.Ecology.IteratedGameMeanDistribution renaming Strategy → TwoStrategy,
  stepProb → twoStepProb, histProb → twoHistProb, outcomeDist → twoOutcomeDist,
  memoryOne → twoMemoryOne, IsNice → TwoIsNice, isNice_memoryOne_iff → twoIsNice_memoryOne_iff,
  outcomeDist_of_isNice → twoOutcomeDist_of_isNice
open Domains.Biology.Ecology.IteratedGameMeanDistribution (isStrategy_vecCons)

/- The outcome of a two-player profile seen from player `0`, with her action first:
`0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`, as in `IteratedGameMeanDistribution`. -/
private def testOutcome (x : Fin 2 → Bool) : Fin 4 :=
  match x 0, x 1 with
  | true, true => 0
  | true, false => 1
  | false, true => 2
  | false, false => 3

/- The profile of an outcome. -/
private def testProfile (o : Fin 4) : Fin 2 → Bool :=
  ![![true, true], ![true, false], ![false, true], ![false, false]] o

private theorem testProfile_testOutcome (x : Fin 2 → Bool) : testProfile (testOutcome x) = x := by
  funext k
  rcases h0 : x 0 <;> rcases h1 : x 1 <;> fin_cases k <;> simp [testOutcome, testProfile, h0, h1]

private theorem testOutcome_testProfile (o : Fin 4) : testOutcome (testProfile o) = o := by
  fin_cases o <;> rfl

/- Two strategies of the two-player model as strategies of this model: player `0` reads each
profile as its outcome from her side, and player `1` from his side, with `CD` and `DC`
exchanged, as player II does in `IteratedGameMeanDistribution`. -/
private def testLift (σ τ : TwoStrategy) : Fin 2 → Strategy 2 :=
  ![⟨fun t h => σ.coop t (testOutcome ∘ h), fun t _ => σ.coop_mem t _⟩,
    ⟨fun t h => τ.coop t (Equiv.swap 1 2 ∘ testOutcome ∘ h), fun t _ => τ.coop_mem t _⟩]

private theorem testLift_profileProb (σ τ : TwoStrategy) (t : ℕ) (h : Fin t → Fin 2 → Bool)
    (x : Fin 2 → Bool) :
    profileProb (testLift σ τ) t h x = twoStepProb σ τ t (testOutcome ∘ h) (testOutcome x) := by
  rw [profileProb, Fin.prod_univ_two]
  rcases h0 : x 0 <;> rcases h1 : x 1 <;>
    simp [testLift, twoStepProb, testOutcome, h0, h1, Function.comp_def]

private theorem testLift_histProb (σ τ : TwoStrategy) :
    ∀ (t : ℕ) (h : Fin t → Fin 2 → Bool),
      histProb (testLift σ τ) t h = twoHistProb σ τ t (testOutcome ∘ h)
  | 0, _ => rfl
  | t + 1, h => by
    change histProb (testLift σ τ) t (Fin.init h) *
        profileProb (testLift σ τ) t (Fin.init h) (h (Fin.last t)) =
      twoHistProb σ τ t (testOutcome ∘ Fin.init h) *
        twoStepProb σ τ t (testOutcome ∘ Fin.init h) (testOutcome (h (Fin.last t)))
    rw [testLift_histProb σ τ t, testLift_profileProb]

-- For two players, the round distributions of this model are those of the two-player model:
-- the weight of a profile in round `t` is the weight of its outcome.
private theorem testLift_outcomeDist (σ τ : TwoStrategy) (t : ℕ) (x : Fin 2 → Bool) :
    outcomeDist (testLift σ τ) t x = twoOutcomeDist σ τ t (testOutcome x) := by
  have hbij : Function.Bijective fun (h : Fin t → Fin 2 → Bool) => testOutcome ∘ h := by
    refine ⟨fun h₁ h₂ heq => funext fun u => ?_, fun h => ⟨testProfile ∘ h, ?_⟩⟩
    · rw [← testProfile_testOutcome (h₁ u), ← testProfile_testOutcome (h₂ u)]
      exact congrArg testProfile (congrFun heq u)
    · funext u
      exact testOutcome_testProfile (h u)
  unfold outcomeDist twoOutcomeDist
  exact Fintype.sum_bijective _ hbij _ _ fun h => by
    rw [testLift_histProb, testLift_profileProb]

-- So two Tit-for-Tat players of the two-player model, both cooperating first, play `CC` in every
-- round of this model too.
example (t : ℕ) :
    outcomeDist (testLift (twoMemoryOne ![1, 0, 1, 0] 1) (twoMemoryOne ![1, 0, 1, 0] 1)) t
        ![true, true] = 1 := by
  have hnice : TwoIsNice (twoMemoryOne ![1, 0, 1, 0] 1) :=
    (twoIsNice_memoryOne_iff _ _).2 ⟨rfl, rfl⟩
  rw [testLift_outcomeDist, twoOutcomeDist_of_isNice hnice hnice]
  rfl
