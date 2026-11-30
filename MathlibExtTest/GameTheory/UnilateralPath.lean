/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.GameTheory.UnilateralPath

open MathlibExt.GameTheory

private def bits (x y : Bool) : Fin 2 → Bool := ![x, y]

private def square : UnilateralPath (fun _ : Fin 2 => Bool) 4 where
  profile := ![bits false false, bits true false, bits true true, bits false true, bits false false]
  mover := ![0, 1, 0, 1]
  step k := by
    apply isUnilateralStep_iff_ne_and_eq_update.mpr
    fin_cases k <;> exact ⟨by decide, by decide⟩

private noncomputable def game : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i s := if i = 0 ∧ s 0 = true ∧ s 1 = true then 1 else 0
  strategy_nonempty _ := ⟨false⟩

-- In order 00 → 10 → 11 → 01 → 00, the changes of the movers' payoffs are 0, 0, -1, 0.
private theorem square_changes (k : Fin 4) :
    game.payoff (square.mover k) (square.profile k.succ) -
      game.payoff (square.mover k) (square.profile k.castSucc) = ![0, 0, -1, 0] k := by
  fin_cases k <;> norm_num [game, square, bits, Fin.succ, Fin.castSucc]

example : square.pathIntegral game = -1 := by
  rw [square.pathIntegral_eq_sum game]
  simp_rw [square_changes]
  norm_num [Fin.sum_univ_succ]

-- Client use of the step API: the third edge is a change by player 0 to false.
example : square.profile (2 : Fin 4).succ = Function.update (square.profile 2) 0 false :=
  (isUnilateralStep_iff_ne_and_eq_update.mp (square.step 2)).2

example : square.IsSimpleClosed := by
  refine square.isSimpleClosed_iff.mpr ⟨square.isClosed_iff.mpr rfl, ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exact False.elim (Bool.noConfusion (congrFun h (0 : Fin 2)))
    | exact False.elim (Bool.noConfusion (congrFun h (1 : Fin 2)))

private def repeated : UnilateralPath (fun _ : Fin 2 => Bool) 4 where
  profile := ![bits false false, bits true false, bits true true, bits true false, bits false false]
  mover := ![0, 1, 1, 0]
  step k := by
    apply isUnilateralStep_iff_ne_and_eq_update.mpr
    fin_cases k <;> exact ⟨by decide, by decide⟩

-- The endpoints agree, but profile 1 repeats immediately before the endpoint.
example : repeated.IsClosed ∧ ¬ repeated.IsSimpleClosed := by
  refine ⟨repeated.isClosed_iff.mpr rfl, ?_⟩
  intro h
  have heq : (1 : Fin 4) = 3 := (repeated.isSimpleClosed_iff.mp h).2 rfl
  exact (by decide : (1 : Fin 4) ≠ 3) heq

private def singleStep : UnilateralPath (fun _ : Fin 2 => Bool) 1 where
  profile := ![bits false true, bits true true]
  mover := fun _ => 0
  step k := by
    apply isUnilateralStep_iff_ne_and_eq_update.mpr
    fin_cases k
    exact ⟨by decide, by decide⟩

-- The one mover's payoff rises from 0 to 1 on 01 → 11.
example : singleStep.pathIntegral game = 1 := by
  rw [singleStep.pathIntegral_eq_sum game, Fin.sum_univ_one]
  norm_num [game, singleStep, bits, Fin.succ, Fin.castSucc]

-- A cost rises from 2 to 5 on the same step when the game encodes costs as negative payoffs.
private noncomputable def cost (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  if i = 0 ∧ s 0 = true ∧ s 1 = true then 5 else 2

private noncomputable def costGame : StrategicGame (Fin 2) (fun _ => Bool) where
  payoff i s := -cost i s
  strategy_nonempty _ := ⟨false⟩

private theorem singleStep_cost_sum :
    (∑ k : Fin 1, (cost (singleStep.mover k) (singleStep.profile k.succ) -
      cost (singleStep.mover k) (singleStep.profile k.castSucc))) = 3 := by
  rw [Fin.sum_univ_one]
  norm_num [cost, singleStep, bits, Fin.succ, Fin.castSucc]

-- The payoff and cost computations have opposite, nonzero results.
example : singleStep.pathIntegral costGame = -3 := by
  rw [singleStep.pathIntegral_eq_sum costGame, Fin.sum_univ_one]
  norm_num [costGame, cost, singleStep, bits, Fin.succ, Fin.castSucc]

example : -singleStep.pathIntegral costGame = 3 :=
  (singleStep.neg_pathIntegral_eq_sum_cost_of_payoff_eq_neg_cost costGame cost
    (fun _ _ => rfl)).trans singleStep_cost_sum

-- No repeated preterminal profiles does not suffice for simplicity without closure.
example : ¬ singleStep.IsClosed ∧ ¬ singleStep.IsSimpleClosed := by
  have hopen : ¬ singleStep.IsClosed := by
    intro h
    cases congrFun (singleStep.isClosed_iff.mp h) (0 : Fin 2)
  exact ⟨hopen, fun h => hopen (singleStep.isSimpleClosed_iff.mp h).1⟩

-- A stuttering step changes no strategy, for either possible label.
example (i : Fin 2) : ¬ IsUnilateralStep i (bits false false) (bits false false) :=
  fun h => (isUnilateralStep_iff_ne_and_eq_update.mp h).1 rfl

-- Both players change in 00 → 11; neither player alone can be the mover.
example (i : Fin 2) : ¬ IsUnilateralStep i (bits false false) (bits true true) := by
  intro h
  have heq := (isUnilateralStep_iff_ne_and_eq_update.mp h).2
  fin_cases i
  · have h' := (congrFun heq (1 : Fin 2)).trans (Function.update_of_ne (by decide) _ _)
    cases h'
  · have h' := (congrFun heq (0 : Fin 2)).trans (Function.update_of_ne (by decide) _ _)
    cases h'

-- No assumptions on player equality, finiteness of the game, or the payoff values.
example {ι : Type*} {S : ι → Type*} (G : StrategicGame ι S) (s : ∀ i, S i) :
    ∃ γ : UnilateralPath S 0, γ.IsSimpleClosed ∧ γ.pathIntegral G = 0 := by
  let γ : UnilateralPath S 0 := ⟨fun _ => s, Fin.elim0, fun k => k.elim0⟩
  refine ⟨γ, γ.isSimpleClosed_iff.mpr ⟨γ.isClosed_iff.mpr rfl, ?_⟩, ?_⟩
  · intro k
    exact k.elim0
  · rw [γ.pathIntegral_eq_sum]
    exact Finset.sum_empty
