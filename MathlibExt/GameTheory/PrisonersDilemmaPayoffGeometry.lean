/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PayoffGeometry
public import MathlibExt.GameTheory.PrisonersDilemmaStageGame

/-!
# Minmax payoffs of the prisoner's dilemma

For the stage game `RepeatedPrisonersDilemma.Payoffs.stageGame` of a prisoner's dilemma with
`S ≤ P ≤ T`, each player's minmax payoff `StrategicGame.minmaxPayoff` is the mutual-defection
payoff `P`: the opponent's defection holds the player to `max S P = P`, and against any mixed
strategy of the opponent, defecting earns at least `P`. Mutual cooperation pays `R` and mutual
defection pays `P`. For `Payoffs.classic = (5, 3, 1, 0)` the minmax payoffs are `1` and mutual
cooperation pays `3`.

## Convention

`StrategicGame.minmaxPayoff` is the convention of `MathlibExt.GameTheory.PayoffGeometry`: the
opponent mixes and the player best-responds. It is not the deterministic-punishment minmax of
Osborne and Rubinstein §8.5 (`StrategicGame.pureMinmaxPayoff`), although for the prisoner's
dilemma with `S ≤ P ≤ T` both equal `P`.

## Main results

* `RepeatedPrisonersDilemma.Payoffs.stageGame_minmaxPayoff`: `minmax = P` when `S ≤ P ≤ T`.
* `RepeatedPrisonersDilemma.Payoffs.classic_minmaxPayoff`: `minmax = 1` for `(5, 3, 1, 0)`.
* `RepeatedPrisonersDilemma.Payoffs.classic_payoff_cooperate`: mutual cooperation pays `3`.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), §2.3 (the
  prisoner's dilemma).
-/

@[expose] public section

namespace MathlibExt.GameTheory.RepeatedPrisonersDilemma

namespace Payoffs

open Convexity Finset StrategicGame
open MixedNashExistence (pureExpectedPayoff)

private theorem not_ne (i : Bool) : (!i) ≠ i := by
  cases i <;> decide

/-- Mutual cooperation pays each player the reward `R`. -/
theorem stageGame_payoff_cooperate (g : Payoffs) (i : Bool) :
    g.stageGame.payoff i (fun _ => true) = g.reward :=
  rfl

/-- Mutual defection pays each player the punishment `P`. -/
theorem stageGame_payoff_defect (g : Payoffs) (i : Bool) :
    g.stageGame.payoff i (fun _ => false) = g.punishment :=
  rfl

/-- **Minmax payoff of the prisoner's dilemma.** If `S ≤ P ≤ T`, each player's mixed minmax
payoff is the mutual-defection payoff `P`. -/
theorem stageGame_minmaxPayoff (g : Payoffs) (hSP : g.sucker ≤ g.punishment)
    (hPT : g.punishment ≤ g.temptation) (i : Bool) :
    g.stageGame.minmaxPayoff i = g.punishment := by
  refine le_antisymm ?_ (g.stageGame.le_minmaxPayoff i fun σ => ?_)
  · refine (g.stageGame.minmaxPayoff_le_bestResponseValue i
      fun _ => StdSimplex.single false).trans ?_
    rw [bestResponseValue_single]
    refine sup'_le _ _ fun b _ => ?_
    simp only [stageGame, Function.update_self, Function.update_of_ne (not_ne i)]
    cases b
    · exact le_rfl
    · exact hSP
  · refine le_trans ?_ (g.stageGame.pureExpectedPayoff_le_bestResponseValue i σ false)
    refine le_expectedPayoff_of_forall _ _ _ _ fun a ha => ?_
    have hai : a i = false := by
      by_contra hne
      apply ha i
      simp only [Function.update_self, StdSimplex.weights_single]
      exact Finsupp.single_eq_of_ne hne
    change g.punishment ≤ g.stage (a i) (a (!i))
    rw [hai]
    cases a (!i)
    · exact le_rfl
    · exact hPT

/-- For `(T, R, P, S) = (5, 3, 1, 0)`, each player's minmax payoff is `1`. -/
theorem classic_minmaxPayoff (i : Bool) : classic.stageGame.minmaxPayoff i = 1 :=
  classic.stageGame_minmaxPayoff classic_sucker_lt_punishment.le
    (by norm_num [classic]) i

/-- For `(T, R, P, S) = (5, 3, 1, 0)`, mutual cooperation pays each player `3`. -/
theorem classic_payoff_cooperate (i : Bool) : classic.stageGame.payoff i (fun _ => true) = 3 :=
  rfl

end Payoffs

end MathlibExt.GameTheory.RepeatedPrisonersDilemma
