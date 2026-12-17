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

For the stage game `EvolutionaryGame.symmetricGame g.stage` of a payoff table `g : Payoffs`
with `S ≤ P ≤ T`, not necessarily a prisoner's dilemma (players `0` and `1`; action `true` =
cooperate, `false` = defect), each player's minmax payoff `StrategicGame.minmaxPayoff` is the
mutual-defection payoff `P`: the opponent's defection holds the player to `max S P = P`, and
against any mixed strategy of the opponent, defecting earns at least `P`. Mutual cooperation pays
`R` and mutual defection pays `P`. For `Payoffs.classic = (5, 3, 1, 0)` the minmax payoffs are
`1` and mutual cooperation pays `3`.

## Convention

`StrategicGame.minmaxPayoff` is the convention of `MathlibExt.GameTheory.PayoffGeometry`: the
opponent mixes and the player best-responds (the minimax value of Fudenberg and Maskin, 1986).
It is not the deterministic-punishment minmax of Osborne and Rubinstein §8.5
(`StrategicGame.pureMinmaxPayoff`), although for every payoff table with `S ≤ P ≤ T` both
equal `P`.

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

private theorem payoff_zero (g : Payoffs) (a : Fin 2 → Bool) :
    (EvolutionaryGame.symmetricGame g.stage).payoff 0 a = g.stage (a 0) (a 1) := by
  rfl

private theorem payoff_one (g : Payoffs) (a : Fin 2 → Bool) :
    (EvolutionaryGame.symmetricGame g.stage).payoff 1 a = g.stage (a 1) (a 0) := by
  rfl

private theorem one_ne_zero' : (1 : Fin 2) ≠ 0 := by
  decide

/-- Mutual cooperation pays each player the reward `R`. -/
theorem stageGame_payoff_cooperate (g : Payoffs) (i : Fin 2) :
    (EvolutionaryGame.symmetricGame g.stage).payoff i (fun _ => true) = g.reward := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact g.payoff_zero _
  · exact g.payoff_one _

/-- Mutual defection pays each player the punishment `P`. -/
theorem stageGame_payoff_defect (g : Payoffs) (i : Fin 2) :
    (EvolutionaryGame.symmetricGame g.stage).payoff i (fun _ => false) = g.punishment := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact g.payoff_zero _
  · exact g.payoff_one _

/-- **Minmax payoff of the stage game.** For any payoff table with `S ≤ P ≤ T`, a prisoner's
dilemma or not, each player's mixed minmax payoff is the mutual-defection payoff `P`. -/
theorem stageGame_minmaxPayoff (g : Payoffs) (hSP : g.sucker ≤ g.punishment)
    (hPT : g.punishment ≤ g.temptation) (i : Fin 2) :
    (EvolutionaryGame.symmetricGame g.stage).minmaxPayoff i = g.punishment := by
  set G := EvolutionaryGame.symmetricGame g.stage
  refine le_antisymm ?_ (G.le_minmaxPayoff i fun σ => ?_)
  · refine (G.minmaxPayoff_le_bestResponseValue i fun _ => StdSimplex.single false).trans ?_
    rw [bestResponseValue_single]
    refine sup'_le _ _ fun b _ => ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [g.payoff_zero, Function.update_self, Function.update_of_ne one_ne_zero']
      cases b
      · exact le_rfl
      · exact hSP
    · rw [g.payoff_one, Function.update_self, Function.update_of_ne one_ne_zero'.symm]
      cases b
      · exact le_rfl
      · exact hSP
  · refine le_trans ?_ (G.pureExpectedPayoff_le_bestResponseValue i σ false)
    refine le_expectedPayoff_of_forall _ _ _ _ fun a ha => ?_
    have hai : a i = false := by
      by_contra hne
      apply ha i
      simp only [Function.update_self, StdSimplex.weights_single]
      exact Finsupp.single_eq_of_ne hne
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [g.payoff_zero, hai]
      cases a 1
      · exact le_rfl
      · exact hPT
    · rw [g.payoff_one, hai]
      cases a 0
      · exact le_rfl
      · exact hPT

/-- For `(T, R, P, S) = (5, 3, 1, 0)`, each player's minmax payoff is `1`. -/
theorem classic_minmaxPayoff (i : Fin 2) :
    (EvolutionaryGame.symmetricGame classic.stage).minmaxPayoff i = 1 :=
  classic.stageGame_minmaxPayoff classic_sucker_lt_punishment.le
    (by norm_num [classic]) i

/-- For `(T, R, P, S) = (5, 3, 1, 0)`, mutual cooperation pays each player `3`. -/
theorem classic_payoff_cooperate (i : Fin 2) :
    (EvolutionaryGame.symmetricGame classic.stage).payoff i (fun _ => true) = 3 :=
  classic.stageGame_payoff_cooperate i

end Payoffs

end MathlibExt.GameTheory.RepeatedPrisonersDilemma
