/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EvolutionaryGame
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.GameTheory.EvolutionaryGame`

The relations between two strategies and evolutionary stability are not vacuous, on games with
two strategies, `true` and `false`:

* in a coordination game the two strategies are bistable, do not coexist, and the better one is
  evolutionarily stable;
* in a Hawk–Dove game the two strategies coexist and are not bistable;
* in a Prisoner's Dilemma defection dominates cooperation and not the other way round, and
  defection is evolutionarily stable while cooperation is not;
* bistability and coexistence exclude each other, and a strategy that earns at least as much as
  another against every strategy dominates it. -/

namespace MathlibExtTest.GameTheory.EvolutionaryGame

open MathlibExt.GameTheory.EvolutionaryGame

/-- A coordination game: matching on `true` pays `2`, matching on `false` pays `1`, and a
mismatch pays `0`. -/
def coordination (a b : Bool) : ℝ :=
  if a = b then (if a then 2 else 1) else 0

example : Bistable coordination true false := by
  norm_num [Bistable, coordination]

example : ¬ Coexist coordination true false := by
  norm_num [Coexist, coordination]

example : IsEvolutionarilyStable coordination true := by
  intro t ht
  cases t
  · left
    norm_num [coordination]
  · exact absurd rfl ht

/-- A Hawk–Dove game: two hawks (`true`) earn `-1`, a hawk earns `2` against a dove, a dove
earns `0` against a hawk, and two doves earn `1`. -/
def hawkDove : Bool → Bool → ℝ
  | true, true => -1
  | true, false => 2
  | false, true => 0
  | false, false => 1

example : Coexist hawkDove true false := by
  norm_num [Coexist, hawkDove]

example : ¬ Bistable hawkDove true false := by
  norm_num [Bistable, hawkDove]

/-- A Prisoner's Dilemma with cooperation `true` and defection `false`, and payoffs
`(T, R, P, S) = (5, 3, 1, 0)`. -/
def prisonersDilemma : Bool → Bool → ℝ
  | true, true => 3
  | true, false => 0
  | false, true => 5
  | false, false => 1

example : Dominates prisonersDilemma false true := by
  norm_num [Dominates, prisonersDilemma]

example : ¬ Dominates prisonersDilemma true false := by
  norm_num [Dominates, prisonersDilemma]

/-- Defection earns at least as much as cooperation against both strategies. -/
example : Dominates prisonersDilemma false true :=
  Dominates.of_forall_le fun t => by cases t <;> norm_num [prisonersDilemma]

example : IsEvolutionarilyStable prisonersDilemma false := by
  intro t ht
  cases t
  · exact absurd rfl ht
  · left
    norm_num [prisonersDilemma]

example : ¬ IsEvolutionarilyStable prisonersDilemma true := by
  intro h
  rcases h false (by decide) with h | ⟨h, -⟩ <;> norm_num [prisonersDilemma] at h

/-- Bistable strategies do not coexist. -/
example : ¬ Coexist coordination true false :=
  Bistable.not_coexist (by norm_num [Bistable, coordination])

end MathlibExtTest.GameTheory.EvolutionaryGame
