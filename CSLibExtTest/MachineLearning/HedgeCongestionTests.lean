/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HedgeCongestion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Hedge dynamics in affine congestion games

`pigou`: two players and two resources, each player using one resource. Resource `0` costs each
of its users their number, `k`, and resource `1` costs `1`. Every player cost is at most `2`, the
profile in which the players use different resources has social cost `2`, and the bound for Hedge
over four rounds at rate `√(log 2 / 4) / 2` reads `5 + 12 √(log 2 / 4)`.
-/

namespace CSLibExtTest.MachineLearning.HedgeCongestion

open Finset Real
open scoped BigOperators
open Cslib.MachineLearning.Hedge
open MathlibExt.GameTheory.PotentialGame (CongestionGame)
open MathlibExt.GameTheory.NoRegretDynamics (socialCost)
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist)

/-- Two players choosing between resource `0`, which costs `k` to each of its `k` users, and
resource `1`, which costs `1`. -/
def pigou : CongestionGame (Fin 2) (Fin 2) fun _ => Fin 2 where
  uses := fun _ x => {x}
  delay := fun e k => ![1, 0] e * k + ![0, 1] e

theorem pigou_delay (e : Fin 2) (k : ℕ) : pigou.delay e k = ![1, 0] e * k + ![0, 1] e := rfl

theorem pigou_cost (i : Fin 2) (s : Fin 2 → Fin 2) :
    pigou.cost i s = pigou.delay (s i) (pigou.load s (s i)) := by
  simp [CongestionGame.cost, pigou]

theorem pigou_load_le (s : Fin 2 → Fin 2) (e : Fin 2) : pigou.load s e ≤ 2 := by
  simpa [CongestionGame.load] using card_filter_le (univ : Finset (Fin 2)) _

-- Every player cost lies in `[-2, 2]`.
theorem pigou_cost_mem (i : Fin 2) (s : Fin 2 → Fin 2) : pigou.cost i s ∈ Set.Icc (-2 : ℝ) 2 := by
  have key : ∀ (x : Fin 2) (k : ℕ), k ≤ 2 →
      ![(1 : ℝ), 0] x * k + ![0, 1] x ∈ Set.Icc (-2) 2 := by
    intro x k hk
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    fin_cases x <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith
  rw [pigou_cost, pigou_delay]
  exact key _ _ (pigou_load_le s (s i))

def pigouCost (i : Fin 2) (s : Fin 2 → Fin 2) : Set.Icc (-2 : ℝ) 2 :=
  ⟨pigou.cost i s, pigou_cost_mem i s⟩

noncomputable def rate (_ : Fin 2) : Set.Ioi (0 : ℝ) :=
  ⟨√(log 2 / 4) / 2, div_pos (sqrt_pos.2 (div_pos (log_pos (by norm_num)) (by norm_num)))
    (by norm_num)⟩

-- The profile in which the players use different resources has social cost `2`.
theorem socialCost_split : socialCost pigou.cost ![0, 1] = 2 := by
  have h0 : pigou.load ![0, 1] 0 = 1 := by decide
  have h1 : pigou.load ![0, 1] 1 = 1 := by decide
  rw [socialCost, Fin.sum_univ_two, pigou_cost, pigou_cost]
  simp [pigou_delay, h0, h1]
  norm_num

-- Hedge over four rounds: the expected social cost under the averaged law is at most
-- `5/2 · 2 + 3 · 2 · ∑ᵢ √(log 2 / 4)`.
example : ∑ s, (𝔼 t : Fin 4, productDist fun i => (gameDynamics (n := fun _ => 2)
      (fun _ => by norm_num) pigouCost rate t i).2.weights) s * socialCost pigou.cost s ≤
    5 / 2 * 2 + 3 * 2 * ∑ _i : Fin 2, √(log 2 / 4) := by
  have h := expected_socialCost_le_of_affine (n := fun _ => 2) (fun _ => by norm_num) pigou
    (a := ![1, 0]) (b := ![0, 1]) (fun e => by fin_cases e <;> simp)
    (fun e => by fin_cases e <;> simp) pigou_delay (M := 2) (by norm_num) pigouCost
    (fun _ _ => rfl) (T := 4) (by norm_num) rate (fun _ _ => by simp [rate]) ![0, 1]
  rw [socialCost_split] at h
  simpa using h

end CSLibExtTest.MachineLearning.HedgeCongestion
