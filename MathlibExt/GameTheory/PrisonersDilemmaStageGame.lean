/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DominantStrategy
public import MathlibExt.GameTheory.IndirectInvasion
public import MathlibExt.GameTheory.RepeatedPrisonersDilemma
import MathlibExt.GameTheory.NormalForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The prisoner's dilemma as a strategic game

The stage payoffs `RepeatedPrisonersDilemma.Payoffs.stage` give the symmetric two-player game
`EvolutionaryGame.symmetricGame g.stage`: the players are `0` and `1` of `Fin 2`, an action is
`true` (cooperate) or `false` (defect), player `0` receives `g.stage (a 0) (a 1)` and player `1`
receives `g.stage (a 1) (a 0)`. The concrete payoffs `(T, R, P, S) = (5, 3, 1, 0)` are
`Payoffs.classic`.

## Main results

* `RepeatedPrisonersDilemma.Payoffs.isStrictlyDominant_false`: if defecting pays strictly more
  against either action of the opponent (`R < T` and `S < P`), defecting is a strictly dominant
  strategy of each player.
* `RepeatedPrisonersDilemma.Payoffs.symmetricGame_stage_isNash_iff`: under the same hypotheses
  mutual defection is the unique pure Nash equilibrium, derived from strict dominance
  (`StrategicGame.isNash_of_forall_isStrictlyDominant` and
  `StrategicGame.eq_of_isNash_of_forall_isStrictlyDominant`).
* `RepeatedPrisonersDilemma.Payoffs.classic_reward_lt_temptation` and
  `RepeatedPrisonersDilemma.Payoffs.classic_sucker_lt_punishment`: `Payoffs.classic` satisfies
  both hypotheses.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Section 2.3
  (the prisoner's dilemma) and Definition 14.1 (Nash equilibrium).
* R. Axelrod, "The Evolution of Cooperation", section "The Computer Tournament", in A. Gromyko and
  M. Hellman (eds.), *Breakthrough: Emerging New Thinking*, Walker and Company, 1988; adapted from
  R. Axelrod, *The Evolution of Cooperation*, Basic Books, 1984;
  <https://ee.stanford.edu/~hellman/Breakthrough/book/chapters/axelrod.html>.
-/

@[expose] public section

namespace MathlibExt.GameTheory.RepeatedPrisonersDilemma

open EvolutionaryGame

/-- The prisoner's dilemma `(T, R, P, S) = (5, 3, 1, 0)`: defecting against a cooperator pays `5`,
mutual cooperation `3`, mutual defection `1`, and cooperating against a defector `0`.

Source: R. Axelrod, "The Evolution of Cooperation", section "The Computer Tournament" (both
players defect: `1` each; both cooperate: `3` each; one defects while the other cooperates: `5`
to the defector and `0` to the cooperator), adapted from R. Axelrod, *The Evolution of
Cooperation*, Basic Books, 1984. -/
def Payoffs.classic : Payoffs :=
  ⟨5, 3, 1, 0⟩

namespace Payoffs

/-- **Defection is strictly dominant.** If defecting pays strictly more against either action of
the opponent (`R < T` and `S < P`), then for each player of `symmetricGame g.stage`, defecting
(`false`) gives a strictly higher payoff than cooperating, whatever the other player does. -/
theorem isStrictlyDominant_false (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (i : Fin 2) :
    DominantStrategy.IsStrictlyDominant (symmetricGame g.stage).payoff i false := by
  intro τ t ht
  have htrue : t = true := by simpa using ht
  subst htrue
  fin_cases i
  · simp only [symmetricGame, Fin.zero_eta, ↓reduceIte, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    cases τ 1
    · simpa [stage] using hSP
    · simpa [stage] using hRT
  · simp only [symmetricGame, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    cases τ 0
    · simpa [stage] using hSP
    · simpa [stage] using hRT

/-- **Unique equilibrium.** If defecting pays strictly more against either action of the opponent
(`R < T` and `S < P`), mutual defection is the unique pure Nash equilibrium of
`symmetricGame g.stage`. Both directions follow from strict dominance. -/
theorem symmetricGame_stage_isNash_iff (g : Payoffs) (hRT : g.reward < g.temptation)
    (hSP : g.sucker < g.punishment) (a : Fin 2 → Bool) :
    (symmetricGame g.stage).IsNash a ↔ a = fun _ => false :=
  ⟨fun h => StrategicGame.eq_of_isNash_of_forall_isStrictlyDominant _ _ _
      (fun i => g.isStrictlyDominant_false hRT hSP i) h,
    fun h => h ▸ StrategicGame.isNash_of_forall_isStrictlyDominant _ _
      (fun i => g.isStrictlyDominant_false hRT hSP i)⟩

/-- In `(5, 3, 1, 0)`, defecting against a cooperator pays more than cooperating: `R < T`. -/
theorem classic_reward_lt_temptation : classic.reward < classic.temptation := by
  norm_num [classic]

/-- In `(5, 3, 1, 0)`, defecting against a defector pays more than cooperating: `S < P`. -/
theorem classic_sucker_lt_punishment : classic.sucker < classic.punishment := by
  norm_num [classic]

end Payoffs

end MathlibExt.GameTheory.RepeatedPrisonersDilemma
