/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.NormalForm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Week 1 exercises: payoff tables, best replies and pure Nash equilibria

Clients of `MathlibExt.GameTheory.StrategicGame`, `StrategicGame.IsBestResponse`,
`StrategicGame.IsNash`, `StrategicGame.isNash_iff_update_le`, `StrategicGame.cost`,
`StrategicGame.ofCost` and `StrategicGame.isNash_iff_isPureNash_cost`.

Action `0` is *cooperate* (C) and action `1` is *defect* (D). The prisoner's dilemma has payoffs
`(3,3)`, `(0,4)`, `(4,0)` and `(1,1)` at `(C,C)`, `(C,D)`, `(D,C)` and `(D,D)`, both players
maximising. Costs are negated utilities, not the opponent's utility.

## Exercises

* `pd_isBestResponse_iff`: against every profile, D is each player's only best reply.
* `pd_isNash_iff`: `(D,D)` is the only pure Nash equilibrium.
* `pd_cooperate_pareto`: `(C,C)` gives both players strictly more than `(D,D)`.
* `pd_ofCost_eq`, `pd_isPureNash_cost_iff`: the same game built from negated costs, and Nash
  read in the cost view.
* `pd_cost_ne_opponent_payoff`: cost is not the opponent's utility in this general-sum game.
* `pdColumnChanged_isBestResponse_zero_iff`, `pdColumnChanged_isNash_DC`,
  `pd_not_isNash_DC`: changing only the column player's payoff leaves the row player's best
  replies unchanged but changes the equilibrium set.
* `pd_payoff_update_row_cooperates`: payoff at an actual unilateral update.
* `singleton_isNash`, `singleton_isBestResponse`: with one action each, every profile is Nash.
-/

namespace MathlibExtTest.GameTheory.StrategicFormExercises

open MathlibExt.GameTheory
open MathlibExt.GameTheory.StrategicGame

/-- Own payoff in the prisoner's dilemma, indexed by own action then the opponent's action. -/
def pdTable : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![4, 1]]

/-- The two-player prisoner's dilemma: player `i` receives `pdTable (σ i) (σ (1 - i))`. -/
def prisonersDilemma : StrategicGame (Fin 2) (fun _ => Fin 2) where
  payoff i σ := pdTable (σ i) (σ (1 - i))
  strategy_nonempty _ := inferInstance

theorem profile_eq (σ : Fin 2 → Fin 2) : σ = ![σ 0, σ 1] := by
  ext i; fin_cases i <;> rfl

/-- Defection is each player's only best reply, against every profile. -/
theorem pd_isBestResponse_iff (i : Fin 2) (σ : Fin 2 → Fin 2) (s : Fin 2) :
    prisonersDilemma.IsBestResponse i σ s ↔ s = 1 := by
  rw [profile_eq σ]
  generalize σ 0 = a
  generalize σ 1 = b
  unfold IsBestResponse
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases s <;>
    simp [prisonersDilemma, pdTable, Fin.forall_fin_two, Function.update] <;> norm_num

/-- `(D,D)` is the unique pure Nash equilibrium of the prisoner's dilemma. -/
theorem pd_isNash_iff (σ : Fin 2 → Fin 2) : prisonersDilemma.IsNash σ ↔ σ = ![1, 1] := by
  constructor
  · intro h
    rw [profile_eq σ, (pd_isBestResponse_iff 0 σ (σ 0)).1 (h 0),
      (pd_isBestResponse_iff 1 σ (σ 1)).1 (h 1)]
  · rintro rfl i
    exact (pd_isBestResponse_iff i _ _).2 (by fin_cases i <;> rfl)

/-- `(C,C)` is Pareto superior to the equilibrium `(D,D)`. -/
theorem pd_cooperate_pareto (i : Fin 2) :
    prisonersDilemma.payoff i ![1, 1] < prisonersDilemma.payoff i ![0, 0] := by
  fin_cases i <;> simp [prisonersDilemma, pdTable]

/-- The negated costs of the prisoner's dilemma. -/
def pdCost (i : Fin 2) (σ : Fin 2 → Fin 2) : ℝ := -pdTable (σ i) (σ (1 - i))

/-- Building the game from negated costs gives the prisoner's dilemma back. -/
theorem pd_ofCost_eq : ofCost pdCost (fun _ => inferInstance) = prisonersDilemma := by
  simp [ofCost, pdCost, prisonersDilemma]

/-- Nash in the cost view: `(D,D)` is the unique profile that no unilateral change makes
cheaper for the deviator. -/
theorem pd_isPureNash_cost_iff (σ : Fin 2 → Fin 2) :
    IsPureNash prisonersDilemma.cost σ ↔ σ = ![1, 1] := by
  rw [← isNash_iff_isPureNash_cost, pd_isNash_iff]

/-- Negative client: the row player's cost is not the column player's utility. -/
theorem pd_cost_ne_opponent_payoff :
    prisonersDilemma.cost 0 ![0, 0] ≠ prisonersDilemma.payoff 1 ![0, 0] := by
  norm_num [cost_eq, prisonersDilemma, pdTable]

/-- The row player switching from D to C against D: the profile `(C,D)` pays the row player `0`. -/
theorem pd_payoff_update_row_cooperates :
    prisonersDilemma.payoff 0 (Function.update ![1, 1] 0 0) = 0 := by
  simp [prisonersDilemma, pdTable, Function.update]

/-- The prisoner's dilemma with only the column player's payoff changed: column now gets `1`
for C and `0` for D, whatever the row player does. -/
def pdColumnChanged : StrategicGame (Fin 2) (fun _ => Fin 2) where
  payoff i σ := if i = 0 then pdTable (σ 0) (σ 1) else if σ 1 = 0 then 1 else 0
  strategy_nonempty _ := inferInstance

/-- Changing the column payoff alone leaves every row best reply unchanged. -/
theorem pdColumnChanged_isBestResponse_zero_iff (σ : Fin 2 → Fin 2) (s : Fin 2) :
    pdColumnChanged.IsBestResponse 0 σ s ↔ prisonersDilemma.IsBestResponse 0 σ s := by
  simp [IsBestResponse, pdColumnChanged, prisonersDilemma, Function.update]

/-- After the column change, `(D,C)` is a pure Nash equilibrium. -/
theorem pdColumnChanged_isNash_DC : pdColumnChanged.IsNash ![1, 0] := by
  rw [isNash_iff_update_le]
  intro i t
  fin_cases i <;> fin_cases t <;> norm_num [pdColumnChanged, pdTable, Function.update]

/-- Negative client: `(D,C)` is not an equilibrium of the original game, so the equilibrium set
changed although the row player's best replies did not. -/
theorem pd_not_isNash_DC : ¬ prisonersDilemma.IsNash ![1, 0] := by
  rw [pd_isNash_iff]
  intro h
  have := congrFun h 1
  simp at this

/-- Singleton-action boundary: when every player has exactly one action, every profile is a
pure Nash equilibrium of every game. -/
theorem singleton_isNash {ι : Type*} [DecidableEq ι] (G : StrategicGame ι (fun _ => Unit))
    (σ : ι → Unit) : G.IsNash σ := by
  rw [isNash_iff_update_le]
  intro i t
  rw [show Function.update σ i t = σ from Subsingleton.elim _ _]

/-- With one action, that action is a best reply to every profile. -/
theorem singleton_isBestResponse {ι : Type*} [DecidableEq ι]
    (G : StrategicGame ι (fun _ => Unit)) (i : ι) (σ : ι → Unit) :
    G.IsBestResponse i σ () := fun t => by
  cases t
  exact le_rfl

end MathlibExtTest.GameTheory.StrategicFormExercises
