/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AffineCongestionGame
public import MathlibExt.GameTheory.CongestionGameSingleton

import Mathlib.Tactic

open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics
  MathlibExt.GameTheory.AffineCongestionGame

/-- Affine coefficients of the two-link example: link `0` has slope `1`, link `1` slope `0`. -/
def pigouA : Fin 2 → ℝ := ![1, 0]

/-- Affine coefficients of the two-link example: link `0` has offset `0`, link `1` offset `2`. -/
def pigouB : Fin 2 → ℝ := ![0, 2]

/-- The delays of the two-link example. -/
def pigouDelay (e : Fin 2) (k : ℕ) : ℝ := pigouA e * k + pigouB e

/-- Two players and two links: link `0` costs `k` to each of its `k` users and link `1` costs
`2`, as a singleton congestion game. -/
noncomputable def pigou : CongestionGame (Fin 2) (Fin 2) (fun _ => Fin 2) :=
  CongestionGame.singleton pigouDelay

/-- With both players on link `0`, its load is `2`. -/
example : pigou.load (fun _ => 0) 0 = 2 := by
  show (CongestionGame.singleton pigouDelay).load (fun _ => 0) 0 = 2
  rw [CongestionGame.load_singleton]
  simp

/-- The social costs of the embedded game are those of `CongestionPoA`: `4` with both players on
link `0`, and `3` when they split. -/
example : socialCost pigou.cost (fun _ => 0) =
      MathlibExt.GameTheory.CongestionGame.socialCost pigouA pigouB (fun _ : Fin 2 => 0) ∧
    MathlibExt.GameTheory.CongestionGame.socialCost pigouA pigouB (fun _ : Fin 2 => 0) = 4 ∧
    MathlibExt.GameTheory.CongestionGame.socialCost pigouA pigouB
        (![0, 1] : Fin 2 → Fin 2) = 3 := by
  refine ⟨CongestionGame.socialCost_singleton pigouA pigouB _, ?_, ?_⟩
  · simp [MathlibExt.GameTheory.CongestionGame.socialCost,
      MathlibExt.GameTheory.CongestionGame.loadOf, pigouA, pigouB]
    norm_num
  · have h0 : MathlibExt.GameTheory.CongestionGame.loadOf (![0, 1] : Fin 2 → Fin 2) 0
        = 1 := by
      show (Finset.univ.filter (fun i : Fin 2 => ![0, 1] i = 0)).card = 1
      rw [Finset.card_eq_one]
      exact ⟨0, by ext i; fin_cases i <;> simp⟩
    have h1 : MathlibExt.GameTheory.CongestionGame.loadOf (![0, 1] : Fin 2 → Fin 2) 1
        = 1 := by
      show (Finset.univ.filter (fun i : Fin 2 => ![0, 1] i = 1)).card = 1
      rw [Finset.card_eq_one]
      exact ⟨1, by ext i; fin_cases i <;> simp⟩
    simp [MathlibExt.GameTheory.CongestionGame.socialCost, Fin.sum_univ_two, pigouA, pigouB,
      h0, h1]
    norm_num

/-- Both players on link `0` is a pure Nash equilibrium: switching to link `1` also costs `2`. -/
example : IsPureNash pigou.cost (fun _ => 0) := by
  show IsPureNash (CongestionGame.singleton pigouDelay).cost (fun _ : Fin 2 => 0)
  rw [CongestionGame.isPureNash_singleton_iff]
  intro i r
  fin_cases i <;> fin_cases r <;> simp [pigouDelay, pigouA, pigouB]

/-- Both players on link `1` is not: either player lowers its cost from `2` to `1` by switching
to link `0`. -/
example : ¬ IsPureNash pigou.cost (fun _ => 1) := by
  show ¬ IsPureNash (CongestionGame.singleton pigouDelay).cost (fun _ : Fin 2 => 1)
  rw [CongestionGame.isPureNash_singleton_iff]
  push Not
  refine ⟨0, 0, ?_⟩
  simp [pigouDelay, pigouA, pigouB]
  show (Finset.univ.filter (fun j : Fin 2 =>
    Function.update (fun _ : Fin 2 => 1) 0 0 j = 0)).card ≤ 1
  rw [Finset.card_eq_one.mpr ⟨0, by ext j; fin_cases j <;> simp [Function.update]⟩]

/-- The split profile `![0, 1]` is a pure Nash equilibrium: player `1` switching to link `0`
meets load `2` and pays `2`, its current cost. (Counting the destination load before the move
would give `1`, wrongly calling the move an improvement.) -/
example : IsPureNash pigou.cost ![0, 1] := by
  show IsPureNash (CongestionGame.singleton pigouDelay).cost ![0, 1]
  rw [CongestionGame.isPureNash_singleton_iff]
  intro i r
  fin_cases i <;> fin_cases r <;> simp [pigouDelay, pigouA, pigouB] <;> decide

/-- Through the embedding, the general bound `socialCost_le_of_isPureNash_of_affine` gives the
singleton upper bound `5/2` in the cost model of `CongestionPoA`. -/
example {s : Fin 2 → Fin 2} (hs : IsPureNash pigou.cost s) (t : Fin 2 → Fin 2) :
    MathlibExt.GameTheory.CongestionGame.socialCost pigouA pigouB s ≤
      5 / 2 * MathlibExt.GameTheory.CongestionGame.socialCost pigouA pigouB t := by
  rw [← CongestionGame.socialCost_singleton pigouA pigouB s,
    ← CongestionGame.socialCost_singleton pigouA pigouB t]
  exact socialCost_le_of_isPureNash_of_affine (G := pigou)
    (fun e => by fin_cases e <;> simp [pigouA])
    (fun e => by fin_cases e <;> simp [pigouB])
    (fun _ _ => rfl) hs t

/-- `congestion_poa` applies to every pure Nash equilibrium of an embedded singleton game with
nonnegative affine delays: its deviation hypothesis follows from `IsPureNash`. -/
example {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {a b : R → ℝ} (ha : ∀ r, 0 ≤ a r)
    (hb : ∀ r, 0 ≤ b r) {s : Fin n → R}
    (hs : IsPureNash (CongestionGame.singleton fun e k => a e * k + b e).cost s)
    (opt : Fin n → R) :
    MathlibExt.GameTheory.CongestionGame.socialCost a b s ≤
      5 / 2 * MathlibExt.GameTheory.CongestionGame.socialCost a b opt :=
  MathlibExt.GameTheory.CongestionGame.congestion_poa _ _ ha hb s opt
    (fun i => (CongestionGame.cost_le_cost_update_singleton_iff a b s i (opt i)).mp (hs i (opt i)))

#print axioms CongestionGame.load_singleton
#print axioms CongestionGame.cost_singleton
#print axioms CongestionGame.isPureNash_singleton_iff
#print axioms CongestionGame.load_singleton_eq_loadOf
#print axioms CongestionGame.socialCost_singleton
#print axioms CongestionGame.cost_le_cost_update_singleton_iff
