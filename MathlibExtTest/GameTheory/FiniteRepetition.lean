/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FiniteRepetition
public import Mathlib.Tactic.NormNum

/-! Examples for `MathlibExt.GameTheory.FiniteRepetition`, using a coordination game with two pure
stage equilibria: matching on `true` pays `2` to each player, matching on `false` pays `1`, and a
mismatch pays `0`. Without a unique stage equilibrium, subgame-perfect play is not determined:
both constant stage equilibria are subgame perfect, and a subgame-perfect equilibrium may choose
its last-round equilibrium according to the first-round outcome. With horizon zero every profile
is subgame perfect. Regressions check past and off-path subgame payoffs and that play after the
horizon is ignored. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.FiniteRepetition

open MathlibExt.GameTheory MathlibExt.GameTheory.FiniteRepetition

/-- The public histories of the two-player game with actions `Bool`. -/
abbrev H2 : Type := History fun _ : Bool => Bool

/-- The stage profile in which player `false` plays `x` and player `true` plays `y`. -/
def prof (x y : Bool) : Bool → Bool := fun i => if i then y else x

/-- A coordination game with two pure stage equilibria: matching on `true` pays `2` to each
player, matching on `false` pays `1`, and a mismatch pays `0`. -/
def coord : StrategicGame Bool (fun _ => Bool) where
  payoff i a := if a i = a (!i) then (if a i then 2 else 1) else 0
  strategy_nonempty _ := ⟨true⟩

/-- Matching on `true` is a stage equilibrium of the coordination game. -/
theorem test_coord_nash_true : coord.IsNash (fun _ => true) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  cases i <;> cases t <;> simp [coord]

/-- Matching on `false` is a stage equilibrium of the coordination game. -/
theorem test_coord_nash_false : coord.IsNash (fun _ => false) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  cases i <;> cases t <;> simp [coord]

/-- A mismatch is not a stage equilibrium of the coordination game. -/
theorem test_coord_not_nash_mismatch : ¬ coord.IsNash (prof true false) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro h
  have := h false false
  norm_num [coord, prof] at this

/-- Without a unique stage equilibrium, subgame-perfect play is not determined: both constant
stage equilibria are subgame perfect in the two-round coordination game, and they differ at
the initial history. -/
theorem test_coord_two_spe :
    IsSubgamePerfect coord 2 (fun _ _ => true) ∧ IsSubgamePerfect coord 2 (fun _ _ => false) ∧
      (fun (_ : Bool) (_ : H2) => true) ≠ fun _ _ => false := by
  refine ⟨isSubgamePerfect_of_play_eq test_coord_nash_true 2 fun _ _ => rfl,
    isSubgamePerfect_of_play_eq test_coord_nash_false 2 fun _ _ => rfl, ?_⟩
  intro h
  have := congrFun (congrFun h false) []
  simp at this

/-- History-dependent selection: in the first round play `true`; in the second round play
`true` after mutual `true` and `false` after any other first-round outcome. -/
def select : Profile fun _ : Bool => Bool
  | _, [] => true
  | _, a :: _ => a false && a true

/-- The history-dependent selection is subgame perfect in the two-round coordination game,
checked through the one-shot deviation principle. -/
theorem test_select_spe : IsSubgamePerfect coord 2 select := by
  rw [isSubgamePerfect_iff_oneShot]
  intro h hlen i b
  rcases h with _ | ⟨c, _ | ⟨d, t⟩⟩
  · cases i <;> cases b <;>
      simp [select, play, contPayoff_succ, coord] <;> norm_num
  · cases hc : (c false && c true) <;> cases i <;> cases b <;>
      simp [select, play, coord, hc]
  · simp only [List.length_cons] at hlen
    omega

/-- The selected second-round equilibrium depends on the first-round history. -/
theorem test_select_history_dependent :
    play select [prof true true] = (fun _ => true) ∧
      play select [prof true false] = (fun _ => false) := by
  constructor <;> funext i <;> simp [play, select, prof]

/-- Playing the mismatch in the last round is not subgame perfect: the last-round subgame
requires a stage equilibrium at every history. -/
theorem test_mismatch_not_spe : ¬ IsSubgamePerfect coord 1 (fun i _ => prof true false i) := by
  intro h
  have hN := h [] (Nat.zero_le 1)
  rw [subgame_isNash_iff_of_length_succ (by rfl)] at hN
  exact test_coord_not_nash_mismatch hN

/-- Zero-horizon boundary: with no rounds, even the mismatch profile is subgame perfect. -/
theorem test_mismatch_spe_zero : IsSubgamePerfect coord 0 (fun i _ => prof true false i) :=
  isSubgamePerfect_zero _

/-- Regression for past payoffs: the past payoff of a two-round history adds both rounds. -/
theorem test_pastPayoff_two_rounds :
    pastPayoff coord false [prof true true, prof false false] = 3 := by
  norm_num [pastPayoff, coord, prof]

/-- Off-path subgame payoff: after the first-round history `(false, false)`, which `select` never
reaches, in a three-round game `select` plays `(false, false)` twice more, so player `false` earns
past payoff `1` plus continuation payoff `1 + 1`. -/
theorem test_select_offPath_payoff :
    (subgame coord 3 [prof false false]).payoff false select = 3 := by
  norm_num [subgame, contPayoff_succ, pastPayoff, play, select, coord, prof]

/-- Direct two-round payoff of `select` from the root: two rounds of matching on `true`. -/
theorem test_select_root_payoff : (subgame coord 2 []).payoff false select = 4 := by
  norm_num [subgame, contPayoff_succ, pastPayoff, play, select, coord]

/-- After-horizon histories are ignored: a profile that matches on `true` before the horizon and
plays a mismatch at every history of length at least `2` is subgame perfect in the two-round
game. -/
theorem test_afterHorizon_ignored :
    IsSubgamePerfect coord 2 (fun i h => if h.length < 2 then true else prof true false i) :=
  isSubgamePerfect_of_play_eq test_coord_nash_true 2 fun h hlen => by
    funext i
    simp [play, hlen]

end MathlibExtTest.GameTheory.FiniteRepetition
