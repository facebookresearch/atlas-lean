/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CyclicRecommendation
public import MathlibExt.GameTheory.RegretMatching
public import MathlibExt.GameTheory.UnconditionalRegretMatching

/-!
# Regret matching on the cyclic three-action game

The game of `CyclicRecommendation` (row payoff `1` on the diagonal, `2` one ahead modulo `3`,
column player indifferent) after the three-round history of actual play `diagonalPlay`:
`(0, 0), (1, 1), (2, 2)`. Every external regret of the row player (player `0`) is `0`, so the
library's unconditional regret matching (`UnconditionalRegretMatching.urm`, after Hart and
Mas-Colell, Econometrica 68 (2000), Theorem B) plays its fallback, the uniform distribution; the
source's (4.2b) allows any distribution when no regret is positive. Player `0`'s total
conditional regret for switching from `2` to `0` is `1` (average `1 / 3`), so its regret matching
((2.2) of the same paper) with `μ = 9` switches from `2` to `0` with probability `1 / 27`.

## Main results

* `regret_diagonalPlay`: every external regret of player `0` is `0`.
* `condRegret_diagonalPlay_two_zero`, `condRegret_diagonalPlay_two_one`: player `0`'s total
  conditional regrets for switching from its last action `2` to `0` and to `1` are `1` and `-1`
  (averages `1 / 3` and `-1 / 3`).
* `regretMatching_diagonalPlay`: the transition probabilities `1 / 27`, `0`, `26 / 27`.
* `urm_diagonalPlay`: the library's unconditional regret matching falls back to probability
  `1 / 3` on each action.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.CyclicRecommendation

open Finset
open MathlibExt.GameTheory.NoRegretDynamics (regret)
open MathlibExt.GameTheory.CorrelatedEquilibrium (condRegret switchGain)
open MathlibExt.GameTheory.RegretMatchingWanted (regretMatching)

/-- All costs of the cyclic game lie in `[-2, 2]`: the cost bound `M = 2`. -/
theorem abs_gameCost_le (i : Fin 2) (s : Fin 2 → Fin 3) : |gameCost i s| ≤ 2 := by
  unfold gameCost rowPayoff
  split_ifs <;> norm_num

/-- `μ = 9` satisfies the bound `μ > 2 M (|Sᵢ| - 1) = 8` of footnote 5 for both players, with the
cost bound `M = 2` of `abs_gameCost_le` and three actions. -/
theorem gameCost_mu_bound (i : Fin 2) :
    2 * 2 * ((Fintype.card ((fun _ : Fin 2 => Fin 3) i) : ℝ) - 1) < 9 := by
  simp only [Fintype.card_fin]
  norm_num

/-- **Every external regret of player `0` is `0`** after the three-round history `diagonalPlay`:
for every action `a`, player `0`'s total regret against always playing `a` is `0`. -/
theorem regret_diagonalPlay (a : Fin 3) :
    regret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 a = 0 := by
  -- each fixed action earns `1 + 2 + 0 = 3` against the columns `0, 1, 2`, as did the play
  fin_cases a <;>
    simp [regret, gameCost, rowPayoff, diagonalPlay, Fin.sum_univ_three, Function.update] <;>
    norm_num

/-- After the three-round history `diagonalPlay`, player `0`'s total conditional regret for
switching from `2` to `0` is `1` (average `1 / 3` over the three rounds). -/
theorem condRegret_diagonalPlay_two_zero :
    condRegret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 2 0 = 1 := by
  -- in the one round where player `0` played `2` (against `2`), action `0` pays `2` instead of `1`
  simp [condRegret, switchGain, gameCost, rowPayoff, diagonalPlay, Function.update]
  norm_num

/-- After the three-round history `diagonalPlay`, player `0`'s total conditional regret for
switching from `2` to `1` is `-1` (average `-1 / 3` over the three rounds). -/
theorem condRegret_diagonalPlay_two_one :
    condRegret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 2 1 = -1 := by
  -- in the one round where player `0` played `2` (against `2`), action `1` pays `0` instead of `1`
  simp [condRegret, switchGain, gameCost, rowPayoff, diagonalPlay, Function.update]

/-- **A worked regret-matching transition.** After the three-round history `diagonalPlay`,
player `0`'s regret matching with `μ = 9` plays `0` with probability `1 / 27`, `1` with
probability `0`, and repeats its last action `2` with probability `26 / 27`. -/
theorem regretMatching_diagonalPlay :
    regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 0 = 1 / 27 ∧
      regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 1 = 0 ∧
      regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 2 = 26 / 27 := by
  -- the last action is `2`; the switch to `0` has weight `max (1 / 3) 0 / 9`, the switch to `1`
  -- has weight `max (-1 / 3) 0 / 9 = 0`
  have hlast : diagonalPlay (Fin.last 2) 0 = 2 := rfl
  have e0 := condRegret_diagonalPlay_two_zero
  have e1 := condRegret_diagonalPlay_two_one
  refine ⟨?_, ?_, ?_⟩
  · simp only [regretMatching, hlast]
    rw [ite_eq_right (by decide), e0]
    norm_num
  · simp only [regretMatching, hlast]
    rw [ite_eq_right (by decide), e1]
    norm_num
  · simp only [regretMatching, hlast]
    have hs : univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [hs, sum_pair (by decide), e0, e1]
    norm_num

/-- **Unconditional regret matching falls back to uniform**: on the average external regrets of
player `0` after the three-round history `diagonalPlay`, the library's unconditional regret
matching `UnconditionalRegretMatching.urm` plays each action with probability `1 / 3`. -/
theorem urm_diagonalPlay (k : Fin 3) :
    UnconditionalRegretMatching.urm
      (WithLp.toLp 2 fun a =>
        regret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 a / 3) k = 1 / 3 := by
  -- every external regret is `0` (`regret_diagonalPlay`), so no regret is positive and `urm`
  -- uses its uniform fallback
  simp [UnconditionalRegretMatching.urm, regret_diagonalPlay]

end MathlibExt.GameTheory.CyclicRecommendation
