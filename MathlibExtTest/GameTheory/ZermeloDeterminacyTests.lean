/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerfectInfoPayoff
import MathlibExt.GameTheory.ZermeloDeterminacy

namespace MathlibExtTest.GameTheory.ZermeloDeterminacy

open MathlibExt.GameTheory
open MathlibExt.GameTheory.PerfectInfoGame

noncomputable section

private def winPayoff (winner i : Fin 2) : ℝ := if i = winner then 1 else 0

private def profilePayoff {t : PerfectInfoGame (Fin 2)} (τ : Profile t) (i : Fin 2) : ℝ :=
  (inducedGame.{0, 0} t).payoff i (fun j => restrict τ j)

private theorem profilePayoff_leaf (payoff : Fin 2 → ℝ) (i : Fin 2) :
    profilePayoff (.leaf payoff) i = payoff i := inducedGame_payoff_leaf payoff _ i

private theorem profilePayoff_node (mover : Fin 2) {n : ℕ}
    (child : Fin (n + 1) → PerfectInfoGame (Fin 2)) (a : Fin (n + 1))
    (sub : ∀ k, Profile (child k)) (i : Fin 2) :
    profilePayoff (.node mover child a sub) i = profilePayoff (sub a) i :=
  inducedGame_payoff_restrict_node mover child a sub i

-- No move is required: the terminal label alone makes player 1 the winner.
example (σ : ∀ j, Strategy (.leaf (winPayoff 1)) j) :
    (inducedGame (.leaf (winPayoff 1))).payoff 0 σ = 0 ∧
    (inducedGame (.leaf (winPayoff 1))).payoff 1 σ = 1 := by
  constructor <;> simp [inducedGame_payoff_leaf, winPayoff]

example : ¬ IsAlternatingWinLose none (.leaf (fun _ => 0)) := by
  intro h
  cases h with
  | leaf winner hpayoff =>
    have hw := hpayoff winner
    rw [ite_eq_left rfl] at hw
    exact zero_ne_one hw

private def leaves (a : Fin 2) : PerfectInfoGame (Fin 2) :=
  Fin.cases (.leaf (winPayoff 0)) (fun _ => .leaf (winPayoff 1)) a

private def leafProfiles (a : Fin 2) : Profile (leaves a) :=
  Fin.cases (motive := fun k => Profile (leaves k))
    (.leaf (winPayoff 0)) (fun _ => .leaf (winPayoff 1)) a

private theorem leaves_win_lose (previous : Option (Fin 2)) (a : Fin 2) :
    IsAlternatingWinLose previous (leaves a) :=
  Fin.cases (motive := fun k => IsAlternatingWinLose previous (leaves k))
    (.leaf 0 fun _ => rfl) (fun _ => .leaf 1 fun _ => rfl) a

-- Player 0 wins by taking action 0; taking action 1 instead gives the win to player 1.
example : profilePayoff (.node 0 leaves 0 leafProfiles) 0 = 1 ∧
    profilePayoff (.node 0 leaves 1 leafProfiles) 0 = 0 := by
  constructor <;> rw [profilePayoff_node]
  · change profilePayoff (.leaf (winPayoff 0)) 0 = 1
    simp [profilePayoff_leaf, winPayoff]
  · change profilePayoff (.leaf (winPayoff 1)) 0 = 0
    simp [profilePayoff_leaf, winPayoff]

private def rootChildren (a : Fin 2) : PerfectInfoGame (Fin 2) :=
  Fin.cases (.leaf (winPayoff 1)) (fun _ => .node 1 leaves) a

private def rootSubprofiles (reply a : Fin 2) : Profile (rootChildren a) :=
  Fin.cases (motive := fun k => Profile (rootChildren k))
    (.leaf (winPayoff 1)) (fun _ => .node 1 leaves reply leafProfiles) a

-- Player 1 can fix their reply to 1 and win for either first move of player 0.
example (first : Fin 2) : profilePayoff (.node 0 rootChildren first (rootSubprofiles 1)) 1 = 1 := by
  have h : first = 0 ∨ first = 1 := by omega
  rcases h with rfl | rfl <;> rw [profilePayoff_node]
  · change profilePayoff (.leaf (winPayoff 1)) 1 = 1
    simp [profilePayoff_leaf, winPayoff]
  · change profilePayoff (.node 1 leaves 1 leafProfiles) 1 = 1
    rw [profilePayoff_node]
    change profilePayoff (.leaf (winPayoff 1)) 1 = 1
    simp [profilePayoff_leaf, winPayoff]

-- If player 0 takes action 1, changing player 1's reply to 0 changes the winner.
example : profilePayoff (.node 0 rootChildren 1 (rootSubprofiles 0)) 1 = 0 := by
  rw [profilePayoff_node]
  change profilePayoff (.node 1 leaves 0 leafProfiles) 1 = 0
  rw [profilePayoff_node]
  change profilePayoff (.leaf (winPayoff 0)) 1 = 0
  simp [profilePayoff_leaf, winPayoff]

example : ¬ IsAlternatingWinLose none (.node 0 (fun _ : Fin 1 => .node 0 leaves)) := by
  intro h
  cases h with
  | node _ hchild =>
    have h' := hchild 0
    cases h' with
    | node hne _ => exact hne rfl

private theorem root_win_lose : IsAlternatingWinLose none (.node 0 rootChildren) :=
  .node (by decide) (fun a =>
    Fin.cases (motive := fun k => IsAlternatingWinLose (some 0) (rootChildren k))
      (.leaf 1 fun _ => rfl) (fun _ => .node (by decide) (leaves_win_lose (some 1))) a)

-- Client of the general theorem, using the same tree and its independently checked hypothesis.
example : ∃ (i : Fin 2) (s : Strategy (.node 0 rootChildren) i),
    ∀ (σ : ∀ j, Strategy (.node 0 rootChildren) j),
      σ i = s → (inducedGame (.node 0 rootChildren)).payoff i σ = 1 :=
  exists_winning_strategy _ root_win_lose

end

end MathlibExtTest.GameTheory.ZermeloDeterminacy
