/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrisonersDilemmaStageGame
public import Mathlib.Tactic.NormNum

/-! Examples for `MathlibExt.GameTheory.PrisonersDilemmaStageGame`: in the prisoner's dilemma
`(T, R, P, S) = (5, 3, 1, 0)`, mutual defection is a Nash equilibrium of the stage game, mutual
cooperation is not, and a payoff table violating `R < T` has mutual cooperation as an additional
equilibrium, so the uniqueness theorem needs its hypotheses. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.PrisonersDilemmaStageGame

open MathlibExt.GameTheory MathlibExt.GameTheory.RepeatedPrisonersDilemma

/-- The stage payoffs are read from `Payoffs.stage`: player `false` defects against a
cooperating player `true` and earns the temptation payoff `5`. -/
theorem test_classic_payoff_temptation :
    Payoffs.classic.stageGame.payoff false (fun i => i) = 5 := by
  simp [Payoffs.stageGame, Payoffs.stage, Payoffs.classic]

/-- Mutual defection is a Nash equilibrium of the `(5, 3, 1, 0)` stage game. -/
theorem test_classic_defect_nash : Payoffs.classic.stageGame.IsNash fun _ => false :=
  (Payoffs.classic.stageGame_isNash_iff Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment _).2 rfl

/-- Mutual cooperation is not a Nash equilibrium of the `(5, 3, 1, 0)` stage game. -/
theorem test_classic_cooperate_not_nash : ¬ Payoffs.classic.stageGame.IsNash fun _ => true := by
  rw [Payoffs.classic.stageGame_isNash_iff Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment]
  intro h
  simpa using congrFun h false

/-- A payoff table with `R = T` (a stag hunt, not a prisoner's dilemma) violating `R < T`. -/
def staghunt : Payoffs :=
  ⟨3, 3, 1, 0⟩

/-- Boundary: without `R < T`, mutual cooperation can also be a stage equilibrium, so the
uniqueness conclusion fails. -/
theorem test_staghunt_cooperate_nash : staghunt.stageGame.IsNash fun _ => true := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  cases i <;> cases t <;> simp [Payoffs.stageGame, Payoffs.stage, staghunt]

end MathlibExtTest.GameTheory.PrisonersDilemmaStageGame
