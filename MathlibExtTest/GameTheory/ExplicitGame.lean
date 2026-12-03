/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExplicitGame
import MathlibExt.GameTheory.LemkeHowson
import MathlibExt.GameTheory.MixedNashSupport

/-!
# Tests for explicit finite-game encodings

Size computations on matching pennies, payoff views of the realization, and
the best-response (support) condition for explicit games and explicit
bimatrix games, as direct applications of `isMixedNash_iff_support` and
`LemkeHowsonWanted.isBimatrixNash_iff`.
-/

open MathlibExt.GameTheory

/-- Matching pennies as an explicit bimatrix game. -/
def matchingPennies : ExplicitBimatrix where
  rows := 2
  cols := 2
  rows_pos := by norm_num
  cols_pos := by norm_num
  rowPayoff := ![![1, -1], ![-1, 1]]
  colPayoff := ![![-1, 1], ![1, -1]]

-- Rational sizes: `0 = 0/1` costs the sign bit and the one-bit denominator.
example : ExplicitGame.ratBitLength 0 = 2 := ExplicitGame.ratBitLength_zero

example : ExplicitGame.ratBitLength (1 / 2 : ℚ) = 4 := by
  simp [ExplicitGame.ratBitLength]
  decide

-- Matching pennies has size 30: header 6, table 24.
example : matchingPennies.size = 30 := by
  decide

-- Its realization has the cast payoffs.
example : matchingPennies.realRowPayoff (⟨0, by decide⟩ : Fin matchingPennies.rows) (⟨1, by decide⟩ : Fin matchingPennies.cols) = -1 := by
  simp [ExplicitBimatrix.realRowPayoff, matchingPennies]

/-- **Best-response (support) condition for explicit games** (Nash 1951; Savani and von Stengel
2006, Lemma 1, applied to each player). For an explicit game `G` and a mixed profile `σ` of its
realization, `σ` is a mixed Nash equilibrium if and only if, for every player `i`, every pure
strategy in the support of `σ i` earns against `σ_{-i}` at least as much as every pure strategy
of `i`. -/
theorem ExplicitGame.isMixedNash_iff_support (G : ExplicitGame)
    (σ : ∀ i, Convexity.StdSimplex ℝ (G.Strategy i)) :
    MixedNashExistence.IsMixedNash G.toStrategicGame.payoff σ ↔
      ∀ i (a : G.Strategy i), (σ i).weights a ≠ 0 → ∀ b : G.Strategy i,
        MixedNashExistence.pureExpectedPayoff G.toStrategicGame.payoff σ i b ≤
          MixedNashExistence.pureExpectedPayoff G.toStrategicGame.payoff σ i a :=
  MixedNashExistence.isMixedNash_iff_support G.toStrategicGame.payoff σ

/-- **Best-response (support) condition for explicit bimatrix games** (Savani and von Stengel
2006, Lemma 1). For an explicit bimatrix game with its payoff matrices cast to `ℝ` and mixed
strategies `x` of player 1 and `y` of player 2, `(x, y)` is a Nash equilibrium if and only if
every row played with positive probability under `x` is a pure best response to `y`, and every
column played with positive probability under `y` is a pure best response to `x`. -/
theorem ExplicitBimatrix.isBimatrixNash_iff (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℝ (Fin G.rows)) (y : Convexity.StdSimplex ℝ (Fin G.cols)) :
    LemkeHowsonWanted.IsBimatrixNash G.realRowPayoff G.realColPayoff x y ↔
      (∀ i, x.weights i ≠ 0 → i ∈ LemkeHowsonWanted.bestResponses₁ G.realRowPayoff y) ∧
        ∀ j, y.weights j ≠ 0 → j ∈ LemkeHowsonWanted.bestResponses₂ G.realColPayoff x :=
  LemkeHowsonWanted.isBimatrixNash_iff G.realRowPayoff G.realColPayoff x y
