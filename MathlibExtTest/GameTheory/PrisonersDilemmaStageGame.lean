/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrisonersDilemmaStageGame
public import Mathlib.Tactic.NormNum

/-! Examples for `MathlibExt.GameTheory.PrisonersDilemmaStageGame`. In the prisoner's dilemma
`(T, R, P, S) = (5, 3, 1, 0)` the four payoff cells are read from `Payoffs.stage`, mutual defection
is a Nash equilibrium of the stage game and mutual cooperation is not. Two boundary payoff tables
show that the uniqueness theorem needs both of its strict hypotheses: with `R = T` mutual
cooperation is also an equilibrium, and with `S = P` there is an asymmetric equilibrium in which
one player cooperates and the other defects. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.PrisonersDilemmaStageGame

open MathlibExt.GameTheory MathlibExt.GameTheory.RepeatedPrisonersDilemma

/-- The stage profile in which player `false` plays `x` and player `true` plays `y`
(`true` = cooperate). -/
def prof (x y : Bool) : Bool → Bool := fun i => if i then y else x

/-- The stage payoffs are read from `Payoffs.stage`: player `false` defects against a
cooperating player `true` and earns the temptation payoff `5`. -/
theorem test_classic_payoff_temptation :
    Payoffs.classic.stageGame.payoff false (fun i => i) = 5 := by
  simp [Payoffs.stageGame, Payoffs.stage, Payoffs.classic]

/-- All four payoff cells of `(5, 3, 1, 0)` for player `false`, and the mirrored cells for player
`true`. -/
theorem test_classic_payoff_cells :
    Payoffs.classic.stageGame.payoff false (prof true true) = 3 ∧
      Payoffs.classic.stageGame.payoff false (prof true false) = 0 ∧
      Payoffs.classic.stageGame.payoff false (prof false true) = 5 ∧
      Payoffs.classic.stageGame.payoff false (prof false false) = 1 ∧
      Payoffs.classic.stageGame.payoff true (prof true false) = 5 ∧
      Payoffs.classic.stageGame.payoff true (prof false true) = 0 := by
  simp [Payoffs.stageGame, Payoffs.stage, Payoffs.classic, prof]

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

/-- Boundary fixture for the hypothesis `R < T`: the payoff table `(3, 3, 1, 0)` with `R = T`.
It is neither a prisoner's dilemma nor an ordinary stag hunt (which has `R > T`); at `R = T`
cooperating against a cooperator is only a weak best response. -/
def boundaryRT : Payoffs :=
  ⟨3, 3, 1, 0⟩

/-- At the boundary `R = T`, mutual cooperation is also a stage equilibrium, so the uniqueness
conclusion fails without `R < T`. -/
theorem test_boundaryRT_cooperate_nash : boundaryRT.stageGame.IsNash fun _ => true := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  cases i <;> cases t <;> simp [Payoffs.stageGame, Payoffs.stage, boundaryRT]

/-- Boundary fixture for the hypothesis `S < P`: the payoff table `(5, 3, 0, 0)` with `S = P`,
where `R < T` still holds. -/
def boundarySP : Payoffs :=
  ⟨5, 3, 0, 0⟩

/-- At the boundary `S = P`, the asymmetric profile in which player `false` cooperates and player
`true` defects is a stage equilibrium: the cooperator is indifferent between `S` and `P`, and the
defector earns `T > R`. -/
theorem test_boundarySP_asymmetric_nash : boundarySP.stageGame.IsNash (prof true false) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i t
  cases i <;> cases t <;> norm_num [Payoffs.stageGame, Payoffs.stage, boundarySP, prof]

/-- At the boundary `S = P`, the asymmetric equilibrium differs from mutual defection, so the
uniqueness conclusion fails without `S < P`. -/
theorem test_boundarySP_not_unique : prof true false ≠ fun _ => false := by
  intro h
  simpa [prof] using congrFun h false

end MathlibExtTest.GameTheory.PrisonersDilemmaStageGame
