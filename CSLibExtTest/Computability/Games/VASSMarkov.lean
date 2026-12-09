/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.VASSMarkov
import Mathlib.Tactic.NormNum

/-! Regression tests for enabled edges, weighted sampling, history-dependent choice and deadlock. -/

open Cslib.Probabilistic MeasureTheory Set
open scoped ENNReal

namespace Cslib.Games.VASSMarkov

private abbrev Q := Fin 4
private def loop : Edge Q 1 := ⟨0, fun _ ↦ 0, 0⟩
private def enter : Edge Q 1 := ⟨0, fun _ ↦ 0, 1⟩
private def decrement : Edge Q 1 := ⟨0, fun _ ↦ -1, 2⟩
private def finish : Edge Q 1 := ⟨1, fun _ ↦ 0, 2⟩
private def redirect : Edge Q 1 := ⟨1, fun _ ↦ 0, 3⟩

private def model : Model Q 1 where
  dimension_pos := by decide
  owner q := if q = 1 then .controller else .random
  edges := {loop, enter, decrement, finish, redirect}
  weight e := if e.val = decrement then ⟨9, by decide⟩
    else if e.val = loop then ⟨3, by decide⟩ else ⟨1, by decide⟩

private def zero : Config Q 1 := ⟨0, fun _ ↦ 0⟩
private def one : Config Q 1 := ⟨0, fun _ ↦ 1⟩
private def target : Config Q 1 := ⟨2, fun _ ↦ 0⟩

-- Same source and signed update, but changing the counter from zero to one enables the edge.
example : decrement ∉ model.enabled zero := by decide
private def decMove : model.Move one := ⟨decrement, by decide⟩
example : model.successor decMove = target := by rfl
example : finish ∉ model.enabled one := by decide -- wrong source, despite a nonnegative sum

example : model.IsPVASS := by
  intro e he hc
  change e ∈ ({loop, enter, decrement, finish, redirect} : Finset (Edge Q 1)) at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · cases hc
  · cases hc
  · cases hc
  · rfl
  · rfl

example : ¬model.IsOneVASS := by
  intro h
  have hu := h decrement (by decide) (by decide)
  have hi := congrFun hu 0
  change (-1 : ℤ) = 0 at hi
  norm_num at hi

private def loopMove : model.Move zero := ⟨loop, by decide⟩
private def enterMove : model.Move zero := ⟨enter, by decide⟩
private theorem atZeroRandom : model.owner zero.state = .random := by decide
private theorem atZeroLive : (model.enabled zero).Nonempty := ⟨enter, enterMove.property⟩

-- The disabled weight 9 does not enter the draw at zero; enabling it changes the denominator.
example : model.totalWeight zero = 4 := by decide
example : model.totalWeight one = 13 := by decide

example : model.randomMove zero atZeroRandom atZeroLive enterMove = (1 : ℝ≥0∞) / 4 ∧
    model.randomMove zero atZeroRandom atZeroLive loopMove = (3 : ℝ≥0∞) / 4 := by
  have ht : model.totalWeight zero = 4 := by decide
  have he : model.moveWeight enterMove = 1 := by decide
  have hl : model.moveWeight loopMove = 3 := by decide
  simp [ht, he, hl]

private theorem enterRatio : (model.moveWeight enterMove : ℝ≥0∞) / model.totalWeight zero =
    (1 : ℝ≥0∞) / 4 := by
  have ht : model.totalWeight zero = 4 := by decide
  have he : model.moveWeight enterMove = 1 := by decide
  simp [ht, he]

example : model.randomSuccessor zero atZeroRandom atZeroLive (model.successor enterMove) =
    (1 : ℝ≥0∞) / 4 := by
  rw [model.randomSuccessor_apply, enterRatio]

private def first : model.History := Model.History.start model zero
private def early : model.History := first.extend model enterMove
private def late : model.History := (first.extend model loopMove).extend model enterMove

private def fromController (c : Config Q 1) (hc : c.state = 1) (takeFinish : Bool) : model.Move c :=
  if takeFinish then
    ⟨finish, model.mem_enabled.mpr ⟨by decide, hc.symm, fun _ ↦ by simp [finish]⟩⟩
  else
    ⟨redirect, model.mem_enabled.mpr ⟨by decide, hc.symm, fun _ ↦ by simp [redirect]⟩⟩

private def chooseByHistory : model.Strategy := fun h ho _ ↦
  fromController h.current (by
    change (if h.current.state = 1 then Owner.controller else Owner.random) = _ at ho
    simpa using ho) (decide (h.past.length = 1))

private def terminal : model.History := early.extend model (fromController early.current rfl true)
private def redirected : model.History := late.extend model (fromController late.current rfl false)

-- The current configurations coincide, but the earlier labeled loop changes the choice.
example : early.current = late.current ∧ early.past = [(zero, enter)] ∧
    late.past = [(zero, loop), (zero, enter)] := by
  exact ⟨rfl, rfl, rfl⟩

example : model.transition chooseByHistory early = PMF.pure terminal ∧
    model.transition chooseByHistory late = PMF.pure redirected ∧
    terminal.current = target ∧ redirected.current.state = 3 := by
  have eh : (model.enabled early.current).Nonempty := ⟨finish, by decide⟩
  have lh : (model.enabled late.current).Nonempty := ⟨redirect, by decide⟩
  rw [model.transition_controller _ early (by decide) eh,
    model.transition_controller _ late (by decide) lh]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem terminalDead : model.Deadlocked terminal.current := by
  change model.enabled terminal.current = ∅
  decide

private noncomputable def finiteOutcome : model.Outcome chooseByHistory zero where
  states
    | 0 => first
    | 1 => early
    | _ + 2 => terminal
  starts := rfl
  step_pos k := by
    rcases k with _ | _ | k
    · exact (model.transition_random_pos_iff chooseByHistory first early atZeroRandom
        atZeroLive).mpr ⟨enterMove, rfl⟩
    · change 0 < model.transition chooseByHistory early terminal
      rw [model.transition_controller _ early (by decide) ⟨finish, by decide⟩]
      change 0 < PMF.pure terminal terminal
      simp
    · change 0 < model.transition chooseByHistory terminal terminal
      rw [model.transition_deadlocked _ _ terminalDead]
      simp

private noncomputable def firstStep : (model.chain chooseByHistory zero).FinitePath
    (model.chain chooseByHistory zero).initial 1 where
  states i := finiteOutcome.states i
  starts := finiteOutcome.starts
  step_pos i := finiteOutcome.step_pos i

-- The cylinder in the actual path measure has the probability of the first enabled edge.
example : model.outcomeMeasure chooseByHistory zero (DTMC.cylinder firstStep) =
    (1 : ℝ≥0∞) / 4 := by
  rw [Model.outcomeMeasure, DTMC.pathMeasure_cylinder]
  have hprob := firstStep.probability_eq_of_transitions
    (fun _ ↦ model.transition chooseByHistory first early) (by
      intro i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl)
  rw [hprob, Fin.prod_univ_one,
    show early = first.extend model enterMove from rfl,
    model.transition_random_apply _ first atZeroRandom atZeroLive enterMove]
  exact enterRatio

-- Finite maximal play reaching a deadlock for the first time at time two.
example : finiteOutcome ∈ model.event .reach chooseByHistory zero 2 := ⟨2, rfl⟩

example : finiteOutcome ∉ model.event .repeated chooseByHistory zero 2 := by
  intro h
  obtain ⟨k, hk, _, hlive⟩ := h 2
  rcases k with _ | _ | k
  · omega
  · omega
  · change (model.enabled terminal.current).Nonempty at hlive
    rw [show model.enabled terminal.current = ∅ from terminalDead] at hlive
    exact Finset.not_nonempty_empty hlive

private theorem targetSure : model.Sure .reach target 2 := by
  refine ⟨chooseByHistory, fun p ↦ ⟨0, ?_⟩⟩
  rw [p.starts]
  rfl

example : model.AlmostSure .reach target 2 := model.almostSure_of_sure targetSure
example : model.LimitSure .reach target 2 :=
  model.limitSure_of_almostSure (model.almostSure_of_sure targetSure)

end Cslib.Games.VASSMarkov
