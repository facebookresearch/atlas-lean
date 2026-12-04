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
column player indifferent) after the diagonal history `(0, 0), (1, 1), (2, 2)`. Every external
regret of the row player is `0`, so the library's unconditional regret matching
(`UnconditionalRegretMatching.urm`, after Hart and Mas-Colell, Econometrica 68 (2000), Theorem B)
plays its fallback, the uniform distribution; the source's (4.2b) allows any distribution when no
regret is positive. The total conditional regret for `2 → 0` is `1` (average `1 / 3`), so regret
matching ((2.2) of the same paper) with `μ = 9` switches from `2` to `0` with probability
`1 / 27`.

## Main results

* `regret_diagonalPlay`: every external regret of the row player is `0`.
* `condRegret_diagonalPlay_two_zero`, `condRegret_diagonalPlay_two_one`: the total conditional
  regrets `1` and `-1` from the last action (averages `1 / 3` and `-1 / 3`).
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

/-- All costs of the cyclic game lie in `[-2, 2]`. -/
theorem abs_gameCost_le (i : Fin 2) (s : Fin 2 → Fin 3) : |gameCost i s| ≤ 2 := by
  unfold gameCost rowPayoff
  split_ifs <;> norm_num

/-- `μ = 9` satisfies the bound `μ > 2 M (|Sᵢ| - 1) = 8` of footnote 5 for both players. -/
theorem gameCost_mu_bound (i : Fin 2) :
    2 * 2 * ((Fintype.card ((fun _ : Fin 2 => Fin 3) i) : ℝ) - 1) < 9 := by
  simp only [Fintype.card_fin]
  norm_num

/-- **Every external regret of player `0` is `0`** on the diagonal history: each fixed action
earns `1 + 2 + 0 = 3`, as did the play. -/
theorem regret_diagonalPlay (a : Fin 3) :
    regret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 a = 0 := by
  fin_cases a <;>
    simp [regret, gameCost, rowPayoff, diagonalPlay, Fin.sum_univ_three, Function.update] <;>
    norm_num

/-- The conditional regret for `2 → 0`: in the one round recommending `2` (against `2`),
action `0` is one ahead and pays `2` instead of `1`. -/
theorem condRegret_diagonalPlay_two_zero :
    condRegret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 2 0 = 1 := by
  simp [condRegret, switchGain, gameCost, rowPayoff, diagonalPlay, Function.update]
  norm_num

/-- The conditional regret for `2 → 1`: action `1` pays `0` against `2`. -/
theorem condRegret_diagonalPlay_two_one :
    condRegret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 2 1 = -1 := by
  simp [condRegret, switchGain, gameCost, rowPayoff, diagonalPlay, Function.update]

/-- **A worked regret-matching transition.** After the diagonal history the last action of
player `0` is `2`; with `μ = 9` it switches to `0` with probability `(1 / 3) / 9 = 1 / 27`,
never to `1`, and repeats `2` with probability `26 / 27`. -/
theorem regretMatching_diagonalPlay :
    regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 0 = 1 / 27 ∧
      regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 1 = 0 ∧
      regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 2 = 26 / 27 := by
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

/-- **Unconditional regret matching falls back to uniform** on the same history: it reads only
the external regrets, which are all `0`, so the library's rule plays its fallback, probability
`1 / 3` on each action. -/
theorem urm_diagonalPlay (k : Fin 3) :
    UnconditionalRegretMatching.urm
      (WithLp.toLp 2 fun a =>
        regret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 a / 3) k = 1 / 3 := by
  simp [UnconditionalRegretMatching.urm, regret_diagonalPlay]

end MathlibExt.GameTheory.CyclicRecommendation
