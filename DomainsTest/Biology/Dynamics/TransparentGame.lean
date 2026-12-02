/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.TransparentGame
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for `Domains.Biology.Dynamics.TransparentGame`:

* **classic games as special cases**: with `p₁ = p₂ = 0` the expected payoff is the payoff
  `u(s₁, s'₁)` of the simultaneous game, and with `p₁ = 1`, `p₂ = 0` it is the payoff of the
  sequential game in which the player always sees the partner's choice first;
* **an average over the outcomes**: the strategy `(1/2; 1/2; 1/2)` earns `(R + S + T + P) / 4`
  against itself, whatever the visibilities;
* **a concrete value**: `(1; 0; 0)` earns `11 / 4` against itself in the Prisoner's Dilemma
  `(T, R, P, S) = (5, 3, 1, 0)` with `p₁ = p₂ = 1/4`;
* **the two players of `game`**: player `1`'s payoff exchanges the visibilities; every pair is
  a Nash equilibrium when all payoffs are equal, and mutual cooperation is not one in the
  simultaneous Prisoner's Dilemma;
* **type payoffs**: with the same visibility `p` for every pair of types, `typePayoff` is the
  equal-visibility expected payoff;
* **the relations of Definition 2 and evolutionary stability are not vacuous**: in a
  coordination game the two strategies are bistable and the better one is evolutionarily
  stable; in a Hawk–Dove game the two strategies coexist; in a Prisoner's Dilemma defection
  dominates cooperation and is evolutionarily stable, and cooperation is not; bistability and
  coexistence exclude each other. -/

namespace DomainsTest.Biology.Dynamics.TransparentGame

open MathlibExt.GameTheory Domains.Biology.Dynamics.TransparentGame

/-! ### Expected payoffs -/

/-- When neither player can see the other's choice (`p₁ = p₂ = 0`), the expected payoff is that
of the simultaneous game, `u(s₁, s'₁)`. -/
example (R S T P : ℝ) (s s' : Strategy) :
    expectedPayoff R S T P 0 0 s s' =
      s.s₁ * s'.s₁ * R + s.s₁ * (1 - s'.s₁) * S + (1 - s.s₁) * s'.s₁ * T +
        (1 - s.s₁) * (1 - s'.s₁) * P := by
  simp only [expectedPayoff]
  ring

/-- When the player always sees the partner's choice first (`p₁ = 1`, `p₂ = 0`), only the
partner's `s'₁` and the player's `s₂` and `s₃` matter. -/
example (R S T P : ℝ) (s s' : Strategy) :
    expectedPayoff R S T P 1 0 s s' =
      s'.s₁ * (s.s₂ * R + (1 - s.s₂) * T) + (1 - s'.s₁) * (s.s₃ * S + (1 - s.s₃) * P) := by
  simp only [expectedPayoff]
  ring

/-- The probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- A player and a partner choosing `A₁` with probability `1/2` in every situation meet each of
the four outcomes with probability `1/4`, whatever the visibilities. -/
example (R S T P p₁ p₂ : ℝ) :
    expectedPayoff R S T P p₁ p₂ ⟨half, half, half⟩ ⟨half, half, half⟩ = (R + S + T + P) / 4 := by
  simp only [expectedPayoff, half]
  ring

/-- `(1; 0; 0)` against itself in the Prisoner's Dilemma `(T, R, P, S) = (5, 3, 1, 0)` with
`p₁ = p₂ = 1/4`: `(1/2) R + (1/4) S + (1/4) T = 3/2 + 5/4`. -/
example : expectedPayoff 3 0 5 1 (1 / 4) (1 / 4) ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ = 11 / 4 := by
  norm_num [expectedPayoff]

/-! ### The strategic game -/

/-- Player `1` sees the partner's choice with probability `p₂`. -/
example (R S T P p₁ p₂ : ℝ) (s s' : Strategy) :
    (game R S T P p₁ p₂).payoff 1 ![s, s'] = expectedPayoff R S T P p₂ p₁ s' s := by
  simp

/-- With all four payoffs equal, every strategy pair is a Nash equilibrium. -/
example (c p₁ p₂ : ℝ) (σ : Fin 2 → Strategy) : (game c c c c p₁ p₂).IsNash σ := by
  rw [game_isNash_iff]
  refine ⟨fun t => le_of_eq ?_, fun t => le_of_eq ?_⟩ <;> simp only [expectedPayoff] <;> ring

/-- In the simultaneous Prisoner's Dilemma (`p₁ = p₂ = 0`) mutual cooperation is no Nash
equilibrium: defecting earns `T = 5` instead of `R = 3`. -/
example : ¬ (game 3 0 5 1 0 0).IsNash ![⟨1, 1, 1⟩, ⟨1, 1, 1⟩] := by
  rw [game_isNash_iff]
  rintro ⟨h, -⟩
  have := h ⟨0, 0, 0⟩
  norm_num [expectedPayoff] at this

/-- With the same visibility `p` for every pair of types, the payoff of type `i` against type `j`
is the equal-visibility expected payoff of their strategies. -/
example (R S T P p : ℝ) (σ : Fin 2 → Strategy) (i j : Fin 2) :
    typePayoff R S T P σ (fun _ _ => p) i j = expectedPayoff R S T P p p (σ i) (σ j) :=
  rfl

/-! ### Relations between two strategies -/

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

example : IsEvolutionarilyStable prisonersDilemma false := by
  intro t ht
  cases t
  · exact absurd rfl ht
  · left
    norm_num [prisonersDilemma]

example : ¬ IsEvolutionarilyStable prisonersDilemma true := by
  intro h
  rcases h false (by decide) with h | ⟨h, -⟩ <;> norm_num [prisonersDilemma] at h

/-- Bistability and coexistence exclude each other. -/
example {X : Type*} (E : X → X → ℝ) (a b : X) (h : Bistable E a b) : ¬ Coexist E a b :=
  fun h' => lt_asymm h.1 h'.1

end DomainsTest.Biology.Dynamics.TransparentGame
