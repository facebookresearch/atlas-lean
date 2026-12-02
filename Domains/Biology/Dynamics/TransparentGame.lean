/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Topology.UnitInterval

/-!
# One-shot transparent two-player games

In a transparent game (Unakafov et al. 2020) two players choose between the actions `A₁` and
`A₂` in continuous time, so one of them may see the partner's choice before committing to its
own. Player 1 sees the partner's choice with probability `p₁`, player 2 with probability `p₂`,
and with probability `1 - p₁ - p₂` neither does, where `p₁, p₂ ≥ 0` and `p₁ + p₂ ≤ 1`. A
strategy `s = (s₁; s₂; s₃)` gives the probability of choosing `A₁` when not seeing the partner's
choice, after seeing the partner choose `A₁`, and after seeing the partner choose `A₂`. With the
payoffs `R` (`A₁` against `A₁`), `S` (`A₁` against `A₂`), `T` (`A₂` against `A₁`) and `P`
(`A₂` against `A₂`), player 1's expected payoff against the strategy `s'` is equation (1) of
the source,

`E(s, s') = (1 - p₁ - p₂) u(s₁, s'₁)`
`  + p₂ s₁ (s'₂ R + (1 - s'₂) S) + p₂ (1 - s₁) (s'₃ T + (1 - s'₃) P)`
`  + p₁ s'₁ (s₂ R + (1 - s₂) T) + p₁ (1 - s'₁) (s₃ S + (1 - s₃) P)`,

where `u(a, b) = a b R + a (1 - b) S + (1 - a) b T + (1 - a) (1 - b) P`. Its first line is the
case where neither player sees the other's choice, the second the case where player 2 sees
player 1's choice, and the third the case where player 1 sees player 2's choice.

## Definitions

* `Strategy`: a strategy `(s₁; s₂; s₃)`, three points of the unit interval.
* `expectedPayoff R S T P p₁ p₂ s s'`: the expected payoff `E(s, s')` of equation (1).
* `game R S T P p₁ p₂`: the transparent game as a two-player `StrategicGame`, so that
  `StrategicGame.IsNash` is the source's Nash equilibrium (Definition 1).
* `typePayoff R S T P σ v i j`: the payoff of type `i` against type `j` in a population of
  types with strategies `σ` and type-dependent visibility probabilities `v`.
* `Dominates E a b`, `Bistable E a b`, `Coexist E a b`: the relations between two strategies
  of a symmetric game with payoff `E` (Definition 2).
* `IsEvolutionarilyStable E s`: `s` is an evolutionarily stable strategy of a symmetric game
  with payoff `E` (Maynard Smith and Price).

## References

* A. M. Unakafov, T. Schultze, A. Gail, S. Moeller, I. Kagan, S. Eule and F. Wolf, "Emergence
  and suppression of cooperation by action visibility in transparent games", PLoS Comput. Biol.
  16(1) (2020) e1007588, Methods: equation (1) and Definitions 1–2,
  <https://doi.org/10.1371/journal.pcbi.1007588>.
* J. Maynard Smith and G. R. Price, "The logic of animal conflict", Nature 246 (1973) 15–18.
* J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge University Press (1982),
  Chapter 2.
-/

@[expose] public section

open MathlibExt.GameTheory

namespace Domains.Biology.Dynamics.TransparentGame

/-- A strategy `(s₁; s₂; s₃)` of the one-shot transparent game (Unakafov et al. 2020): `s₁` is
the probability of choosing `A₁` when not seeing the partner's choice, `s₂` the probability of
choosing `A₁` after seeing the partner choose `A₁`, and `s₃` the probability of choosing `A₁`
after seeing the partner choose `A₂`. Each is a point of the unit interval `[0, 1]`. -/
@[ext]
structure Strategy where
  /-- The probability of choosing `A₁` when not seeing the partner's choice. -/
  s₁ : unitInterval
  /-- The probability of choosing `A₁` after seeing the partner choose `A₁`. -/
  s₂ : unitInterval
  /-- The probability of choosing `A₁` after seeing the partner choose `A₂`. -/
  s₃ : unitInterval

/-- The expected payoff `E(s, s')` of a player using the strategy `s` against a partner using
`s'` in the one-shot transparent game (Unakafov et al. 2020, equation (1)), when the player
sees the partner's choice with probability `p₁` and the partner sees the player's choice with
probability `p₂`. The payoffs are `R` for `A₁` against `A₁`, `S` for `A₁` against `A₂`, `T` for
`A₂` against `A₁` and `P` for `A₂` against `A₂`:

`E(s, s') = (1 - p₁ - p₂) u(s₁, s'₁)`
`  + p₂ s₁ (s'₂ R + (1 - s'₂) S) + p₂ (1 - s₁) (s'₃ T + (1 - s'₃) P)`
`  + p₁ s'₁ (s₂ R + (1 - s₂) T) + p₁ (1 - s'₁) (s₃ S + (1 - s₃) P)`,

with `u(a, b) = a b R + a (1 - b) S + (1 - a) b T + (1 - a) (1 - b) P`. The formula is defined
for all real `p₁` and `p₂`; it is an expected payoff when `p₁, p₂ ≥ 0` and `p₁ + p₂ ≤ 1`. -/
def expectedPayoff (R S T P p₁ p₂ : ℝ) (s s' : Strategy) : ℝ :=
  (1 - p₁ - p₂) * (s.s₁ * s'.s₁ * R + s.s₁ * (1 - s'.s₁) * S + (1 - s.s₁) * s'.s₁ * T +
      (1 - s.s₁) * (1 - s'.s₁) * P) +
    (p₂ * s.s₁ * (s'.s₂ * R + (1 - s'.s₂) * S) + p₂ * (1 - s.s₁) * (s'.s₃ * T + (1 - s'.s₃) * P)) +
    (p₁ * s'.s₁ * (s.s₂ * R + (1 - s.s₂) * T) + p₁ * (1 - s'.s₁) * (s.s₃ * S + (1 - s.s₃) * P))

/-- The one-shot transparent game as a two-player strategic game (Unakafov et al. 2020,
Definition 1). Player `0` (the source's player 1) uses the strategy `σ 0` and sees the
partner's choice with probability `p₁`; player `1` (the source's player 2) uses `σ 1` and sees
the partner's choice with probability `p₂`. Player `0`'s payoff is
`expectedPayoff R S T P p₁ p₂ (σ 0) (σ 1)` and player `1`'s is
`expectedPayoff R S T P p₂ p₁ (σ 1) (σ 0)`, so a Nash equilibrium (`StrategicGame.IsNash`) is a
strategy pair from which neither player gains by switching alone to another strategy. -/
def game (R S T P p₁ p₂ : ℝ) : StrategicGame (Fin 2) fun _ => Strategy where
  payoff i σ :=
    if i = 0 then expectedPayoff R S T P p₁ p₂ (σ 0) (σ 1)
    else expectedPayoff R S T P p₂ p₁ (σ 1) (σ 0)
  strategy_nonempty _ := ⟨⟨0, 0, 0⟩⟩

/-- The expected payoff of a player of type `i` against a partner of type `j` in a population
of player types, where type `i` uses the strategy `σ i` and a player of type `i` sees the
choice of a partner of type `j` with probability `v i j` (Unakafov et al. 2020, one-shot
transparent Prisoner's Dilemma with unequal reaction times): `E(σ i, σ j)` with `p₁ = v i j`
and `p₂ = v j i`. It is an expected payoff when `v i j, v j i ≥ 0` and `v i j + v j i ≤ 1`. -/
def typePayoff {ι : Type*} (R S T P : ℝ) (σ : ι → Strategy) (v : ι → ι → ℝ) (i j : ι) : ℝ :=
  expectedPayoff R S T P (v i j) (v j i) (σ i) (σ j)

/-- In a symmetric two-player game in which `E a b` is the payoff of the strategy `a` against
the strategy `b`, `a` dominates `b` when `E b a ≤ E a a` and `E b b ≤ E a b`: against either
strategy, `a` earns at least as much as `b` (Unakafov et al. 2020, Definition 2, which writes
`Eᵢⱼ` for the payoff of its `i`-th strategy against its `j`-th, here `a` and then `b`:
`E₁₁ ≥ E₂₁` and `E₁₂ ≥ E₂₂`). -/
def Dominates {X : Type*} (E : X → X → ℝ) (a b : X) : Prop :=
  E b a ≤ E a a ∧ E b b ≤ E a b

/-- In a symmetric two-player game in which `E a b` is the payoff of the strategy `a` against
the strategy `b`, the strategies `a` and `b` are bistable when `E b a < E a a` and
`E a b < E b b`: against either strategy, that strategy itself earns strictly more than the
other one (Unakafov et al. 2020, Definition 2, with `a` and `b` its first and second
strategies: `E₁₁ > E₂₁` and `E₁₂ < E₂₂`). -/
def Bistable {X : Type*} (E : X → X → ℝ) (a b : X) : Prop :=
  E b a < E a a ∧ E a b < E b b

/-- In a symmetric two-player game in which `E a b` is the payoff of the strategy `a` against
the strategy `b`, the strategies `a` and `b` coexist when `E a a < E b a` and `E b b < E a b`:
against either strategy, the other one earns strictly more than that strategy itself
(Unakafov et al. 2020, Definition 2, with `a` and `b` its first and second strategies:
`E₁₁ < E₂₁` and `E₁₂ > E₂₂`). -/
def Coexist {X : Type*} (E : X → X → ℝ) (a b : X) : Prop :=
  E a a < E b a ∧ E b b < E a b

/-- The strategy `s` is evolutionarily stable in the symmetric two-player game in which `E a b`
is the payoff of the strategy `a` against the strategy `b` (Maynard Smith and Price 1973): every
other strategy `t` either earns strictly less than `s` against `s`, `E t s < E s s`, or earns
as much as `s` against `s` and strictly less than `s` against `t`, `E t s = E s s` and
`E t t < E s t`. -/
def IsEvolutionarilyStable {X : Type*} (E : X → X → ℝ) (s : X) : Prop :=
  ∀ t, t ≠ s → E t s < E s s ∨ (E t s = E s s ∧ E t t < E s t)

variable {R S T P p₁ p₂ : ℝ}

/- The payoffs of the two players of `game`. -/

@[simp]
theorem game_payoff_zero (σ : Fin 2 → Strategy) :
    (game R S T P p₁ p₂).payoff 0 σ = expectedPayoff R S T P p₁ p₂ (σ 0) (σ 1) := by
  simp [game]

@[simp]
theorem game_payoff_one (σ : Fin 2 → Strategy) :
    (game R S T P p₁ p₂).payoff 1 σ = expectedPayoff R S T P p₂ p₁ (σ 1) (σ 0) := by
  simp [game]

/- A strategy pair is a Nash equilibrium of `game` exactly when each strategy is a best response
to the other, the source's Definition 1. -/

theorem game_isNash_iff (σ : Fin 2 → Strategy) :
    (game R S T P p₁ p₂).IsNash σ ↔
      (∀ t, expectedPayoff R S T P p₁ p₂ t (σ 1) ≤ expectedPayoff R S T P p₁ p₂ (σ 0) (σ 1)) ∧
        ∀ t, expectedPayoff R S T P p₂ p₁ t (σ 0) ≤ expectedPayoff R S T P p₂ p₁ (σ 1) (σ 0) := by
  rw [StrategicGame.isNash_iff_update_le, Fin.forall_fin_two]
  simp

/- Changing one entry of the player's own strategy changes the expected payoff by that change
times a coefficient that depends only on the partner's strategy: the expected payoff is affine
in each entry, so best responses can be found entry by entry. -/

theorem expectedPayoff_update_s₁ (s s' : Strategy) (a : unitInterval) :
    expectedPayoff R S T P p₁ p₂ ⟨a, s.s₂, s.s₃⟩ s' = expectedPayoff R S T P p₁ p₂ s s' +
      (a - s.s₁) * ((1 - p₁ - p₂) * (s'.s₁ * (R - T) + (1 - s'.s₁) * (S - P)) +
        p₂ * (s'.s₂ * R + (1 - s'.s₂) * S - (s'.s₃ * T + (1 - s'.s₃) * P))) := by
  simp only [expectedPayoff]
  ring

theorem expectedPayoff_update_s₂ (s s' : Strategy) (b : unitInterval) :
    expectedPayoff R S T P p₁ p₂ ⟨s.s₁, b, s.s₃⟩ s' =
      expectedPayoff R S T P p₁ p₂ s s' + p₁ * s'.s₁ * (b - s.s₂) * (R - T) := by
  simp only [expectedPayoff]
  ring

theorem expectedPayoff_update_s₃ (s s' : Strategy) (c : unitInterval) :
    expectedPayoff R S T P p₁ p₂ ⟨s.s₁, s.s₂, c⟩ s' =
      expectedPayoff R S T P p₁ p₂ s s' + p₁ * (1 - s'.s₁) * (c - s.s₃) * (S - P) := by
  simp only [expectedPayoff]
  ring

/- A strategy that earns at least as much as `b` against every strategy dominates `b`. -/

theorem dominates_of_forall_le {X : Type*} {E : X → X → ℝ} {a b : X}
    (h : ∀ t, E b t ≤ E a t) : Dominates E a b :=
  ⟨h a, h b⟩

end Domains.Biology.Dynamics.TransparentGame
