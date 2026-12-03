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
* **one entry at a time**: changing the response to a seen cooperation changes the payoff only
  when the partner may cooperate unseen. -/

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

/-! ### One entry at a time -/

/-- Against a partner that never cooperates unseen, the response to a seen cooperation does not
change the payoff. -/
example (R S T P p₁ p₂ : ℝ) (s : Strategy) (b b' y z : unitInterval) :
    expectedPayoff R S T P p₁ p₂ ⟨s.s₁, b, s.s₃⟩ ⟨0, y, z⟩ =
      expectedPayoff R S T P p₁ p₂ ⟨s.s₁, b', s.s₃⟩ ⟨0, y, z⟩ := by
  rw [expectedPayoff_update_s₂ ⟨s.s₁, b', s.s₃⟩ ⟨0, y, z⟩ b]
  simp

end DomainsTest.Biology.Dynamics.TransparentGame
