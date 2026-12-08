/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashSupport
public import MathlibExt.GameTheory.NormalForm

/-!
# Matching pennies

In matching pennies two players each choose one of two sides; the payoffs are `(1, -1)` when
the two choices match and `(-1, 1)` when they differ. At every pure profile the player who gets
`-1` gains by switching sides, so the game has no pure Nash equilibrium.

Its unique mixed Nash equilibrium has each player play each side with probability `1 / 2`.
Against a mixed profile in which players `0` and `1` play `true` with probabilities `p` and `q`,
the sides `true` and `false` earn player `0` the amounts `2q - 1` and `1 - 2q`, and earn player
`1` the amounts `1 - 2p` and `2p - 1`; the two expected payoffs sum to zero. By
`MixedNashExistence.isMixedNash_iff_forall_pureExpectedPayoff_le` a mixed profile is an
equilibrium exactly when no pure deviation pays, which forces `2p - 1` and `2q - 1` to vanish.

## Main declarations

* `MathlibExt.GameTheory.matchingPennies`: the game, as a `StrategicGame` whose sides are
  `true` and `false`.
* `MathlibExt.GameTheory.matchingPennies_no_pure_nash_unique_mixed_nash`: no pure profile is a
  pure Nash equilibrium, and the unique mixed Nash equilibrium plays each side with
  probability `1 / 2`.

## References

* ATLAS roadmap, *Matching pennies has no pure Nash equilibrium*. No external source is
  followed.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity (StdSimplex)
open MixedNashExistence (expectedPayoff pureExpectedPayoff IsMixedNash expectedPayoff_eq_sum
  isMixedNash_iff_forall_pureExpectedPayoff_le)

/-- **Matching pennies.** The strategic game in which players `0` and `1` each choose a side,
`true` or `false`; the payoffs of players `0` and `1` are `1` and `-1` when the two choices
match and `-1` and `1` when they differ.

Source: ATLAS roadmap, *Matching pennies has no pure Nash equilibrium*. -/
def matchingPennies : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i σ := if σ 0 = σ 1 then ![1, -1] i else ![-1, 1] i
  strategy_nonempty _ := inferInstance

-- At a pure profile of matching pennies, the player who gets `-1` gains by switching sides.
private theorem matchingPennies_exists_payoff_lt_update (σ : Fin 2 → Bool) :
    ∃ (i : Fin 2) (t : Bool),
      matchingPennies.payoff i σ < matchingPennies.payoff i (Function.update σ i t) := by
  by_cases h : σ 0 = σ 1
  · refine ⟨1, !σ 1, ?_⟩
    simp [matchingPennies, h]
  · refine ⟨0, σ 1, ?_⟩
    simp [matchingPennies, h]

-- No pure profile of matching pennies is a pure Nash equilibrium of its cost view.
private theorem matchingPennies_not_isPureNash (σ : Fin 2 → Bool) :
    ¬ IsPureNash matchingPennies.cost σ := by
  intro hσ
  obtain ⟨i, t, hlt⟩ := matchingPennies_exists_payoff_lt_update σ
  have hle := hσ i t
  rw [StrategicGame.cost_eq, StrategicGame.cost_eq] at hle
  linarith

-- A sum over the four pure profiles of a two-player game with sides `Bool`.
private theorem sum_profiles (f : (Fin 2 → Bool) → ℝ) :
    ∑ s, f s = f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, piFinTwoEquiv_symm_apply]
  rfl

-- The two weights of a mixed strategy over `Bool` sum to `1`.
private theorem weights_true_add_false (τ : StdSimplex ℝ Bool) :
    τ.weights true + τ.weights false = 1 := by
  simpa [Fintype.sum_bool] using τ.total_of_fintype

-- Player `0`'s payoff from side `a` against `σ`: the probability that player `1` plays `a`
-- minus the probability that it plays `!a`.
private theorem matchingPennies_pureExpectedPayoff_zero (σ : Fin 2 → StdSimplex ℝ Bool)
    (a : Bool) :
    pureExpectedPayoff matchingPennies.payoff σ 0 a = (σ 1).weights a - (σ 1).weights (!a) := by
  cases a <;>
  · simp only [pureExpectedPayoff, expectedPayoff, sum_profiles, Fin.prod_univ_two]
    simp [StdSimplex.weights_single, matchingPennies]
    ring

-- Player `1`'s payoff from side `b` against `σ`: the probability that player `0` plays `!b`
-- minus the probability that it plays `b`.
private theorem matchingPennies_pureExpectedPayoff_one (σ : Fin 2 → StdSimplex ℝ Bool)
    (b : Bool) :
    pureExpectedPayoff matchingPennies.payoff σ 1 b = (σ 0).weights (!b) - (σ 0).weights b := by
  cases b <;>
  · simp only [pureExpectedPayoff, expectedPayoff, sum_profiles, Fin.prod_univ_two]
    simp [StdSimplex.weights_single, matchingPennies]
    ring

-- A mixed profile of matching pennies is a mixed Nash equilibrium exactly when each player
-- plays each side with probability `1 / 2`.
private theorem matchingPennies_isMixedNash_iff (σ : Fin 2 → StdSimplex ℝ Bool) :
    IsMixedNash matchingPennies.payoff σ ↔ ∀ i b, (σ i).weights b = 1 / 2 := by
  have hp := weights_true_add_false (σ 0)
  have hq := weights_true_add_false (σ 1)
  -- The pure payoffs, as differences of the opponent's weights.
  have u0t := matchingPennies_pureExpectedPayoff_zero σ true
  have u0f := matchingPennies_pureExpectedPayoff_zero σ false
  have u1t := matchingPennies_pureExpectedPayoff_one σ true
  have u1f := matchingPennies_pureExpectedPayoff_one σ false
  simp only [Bool.not_true, Bool.not_false] at u0t u0f u1t u1f
  -- Each expected payoff is the average of that player's pure payoffs.
  have e0 := expectedPayoff_eq_sum matchingPennies.payoff σ 0
  have e1 := expectedPayoff_eq_sum matchingPennies.payoff σ 1
  rw [Fintype.sum_bool, u0t, u0f] at e0
  rw [Fintype.sum_bool, u1t, u1f] at e1
  rw [isMixedNash_iff_forall_pureExpectedPayoff_le]
  constructor
  · intro h
    have h0t := h 0 true
    have h0f := h 0 false
    have h1t := h 1 true
    have h1f := h 1 false
    rw [u0t, e0] at h0t
    rw [u0f, e0] at h0f
    rw [u1t, e1] at h1t
    rw [u1f, e1] at h1f
    -- The expected payoffs are opposite and each bounds a payoff and its negative, so both
    -- vanish, and with them the differences of the weights.
    have hx : (σ 0).weights true = (σ 0).weights false := by linarith
    have hy : (σ 1).weights true = (σ 1).weights false := by linarith
    simp only [Fin.forall_fin_two, Bool.forall_bool]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro h i a
    fin_cases i <;> cases a <;> simp [u0t, u0f, u1t, u1f, e0, e1, h]

-- The mixed profile of matching pennies in which each player plays each side with
-- probability `1 / 2`.
private noncomputable def uniformProfile : Fin 2 → StdSimplex ℝ Bool := fun _ =>
  StdSimplex.duple true false (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem uniformProfile_weights (i : Fin 2) (b : Bool) :
    (uniformProfile i).weights b = 1 / 2 := by
  cases b <;> simp [uniformProfile]

/-- **Matching pennies has no pure Nash equilibrium.** In `matchingPennies`, where the payoffs
(player `0`'s first) are `(1, -1)` when the two players' choices match and `(-1, 1)` when they
differ, every pure profile `σ` gives some player `i` a side `t` that strictly raises `i`'s payoff
when `i` alone switches to it. Hence no pure profile is a pure Nash equilibrium (`IsPureNash` of
the costs `StrategicGame.cost`, the negated payoffs). Among the mixed profiles, which give each
player a mixed strategy in `StdSimplex ℝ Bool`, there is exactly one mixed Nash equilibrium
(`MixedNashExistence.IsMixedNash`), and a mixed profile is one exactly when each player plays
each side with probability `1 / 2`.

Source: ATLAS roadmap, *Matching pennies has no pure Nash equilibrium*, which derives the
statement from the definitions of pure and mixed Nash equilibrium; no external source is
followed. -/
theorem matchingPennies_no_pure_nash_unique_mixed_nash :
    (∀ σ : Fin 2 → Bool, ∃ (i : Fin 2) (t : Bool),
      matchingPennies.payoff i σ < matchingPennies.payoff i (Function.update σ i t)) ∧
    (∀ σ : Fin 2 → Bool, ¬ IsPureNash matchingPennies.cost σ) ∧
    (∃! σ : Fin 2 → StdSimplex ℝ Bool, IsMixedNash matchingPennies.payoff σ) ∧
    ∀ σ : Fin 2 → StdSimplex ℝ Bool,
      IsMixedNash matchingPennies.payoff σ ↔ ∀ i b, (σ i).weights b = 1 / 2 := by
  refine ⟨matchingPennies_exists_payoff_lt_update, matchingPennies_not_isPureNash,
    ⟨uniformProfile, (matchingPennies_isMixedNash_iff _).2 uniformProfile_weights, ?_⟩,
    matchingPennies_isMixedNash_iff⟩
  intro σ hσ
  have h := (matchingPennies_isMixedNash_iff σ).1 hσ
  funext i
  rw [← StdSimplex.weights_inj]
  ext b
  rw [h i b, uniformProfile_weights]

end MathlibExt.GameTheory
