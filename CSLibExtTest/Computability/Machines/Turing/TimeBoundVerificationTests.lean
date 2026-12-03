/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.TimeBoundVerification
import Mathlib.Tactic.NormNum

/-!
# Tests for running-time verification

A single-tape machine halts in one transition while leaving a nonblank cell to the left of the
head. An empty multi-tape transition table halts in one transition, with no output bits.
-/

open scoped NNReal
open Cslib.Turing Relation

namespace CSLibExtTest.Computability.Machines.Turing.TimeBoundVerification

private def writeAndMove : SingleTapeTM Bool where
  State := Unit
  q₀ := ()
  tr _ _ := (⟨some true, some .right⟩, none)

private theorem writeAndMove_halts (w : List Bool) : writeAndMove.HaltsWithinTime w 1 :=
  ⟨⟨none, ((writeAndMove.initCfg w).BiTape.write (some true)).moveRight⟩,
    RelatesWithinSteps.single rfl, rfl⟩

example : ¬writeAndMove.HaltsWithinTime [] 0 := writeAndMove.not_haltsWithinTime_zero []

example : writeAndMove.TimeBoundedBy (fun _ ↦ 1) := writeAndMove_halts

-- This tape does not represent an output word under CSLib's output convention.
example (out : List Bool) : ¬writeAndMove.OutputsWithinTime [] out 1 := by
  rintro ⟨n, hn, hrun⟩
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · have hstate := congrArg SingleTapeTM.Cfg.state hrun.zero
    cases hstate
  · obtain ⟨c, hc, hstep⟩ := hrun.succ
    rw [← hc.zero] at hstep
    have hstep' : writeAndMove.step (writeAndMove.initCfg []) =
        some ⟨none, ((writeAndMove.initCfg []).BiTape.write (some true)).moveRight⟩ := rfl
    change writeAndMove.step (writeAndMove.initCfg []) = some (writeAndMove.haltCfg out) at hstep
    rw [hstep'] at hstep
    have hleft := congrArg (fun cfg : writeAndMove.Cfg ↦ cfg.BiTape.left.head)
      (Option.some.inj hstep)
    have hblank : (BiTape.mk₁ out).left.head = none := by cases out <;> rfl
    change (StackTape.cons (some true) (writeAndMove.initCfg []).BiTape.left).head =
      (BiTape.mk₁ out).left.head at hleft
    rw [StackTape.head_cons, hblank] at hleft
    cases hleft

private noncomputable def nonmonotoneBound : ℕ → ℝ≥0
  | 0 => ⟨(3 : ℝ) / 2, by norm_num⟩
  | _ + 1 => 1

example : writeAndMove.TimeBoundedByClass {nonmonotoneBound} := by
  refine ⟨nonmonotoneBound, rfl, (SingleTapeTM.timeBoundedByReal_iff _ _).mpr ?_⟩
  intro w
  obtain ⟨c, ⟨n, hn, hrun⟩, hc⟩ := writeAndMove_halts w
  refine ⟨c, n, ?_, hrun, hc⟩
  have hle : (n : ℝ) ≤ 1 := by exact_mod_cast hn
  cases w.length with
  | zero =>
    change (n : ℝ) ≤ 3 / 2
    exact hle.trans (by norm_num)
  | succ _ => exact hle

private def emptyCode : MultiTapeTM.Code 0 := ⟨[]⟩

example : emptyCode.evalSteps [] 0 = none := by decide
example : emptyCode.evalSteps [] 1 = some [] := by decide

private theorem emptyCode_halted (w : List Bool) : (emptyCode.evalSteps w 1).isSome := by
  simp [emptyCode, MultiTapeTM.Code.evalSteps, MultiTapeTM.Code.Config.step,
    MultiTapeTM.Code.Config.init, MultiTapeTM.Code.Config.apply, MultiTapeTM.Code.act,
    MultiTapeTM.CodeAction.halt]

example : emptyCode.TimeBoundedByClass {(fun _ ↦ 1)} := by
  refine ⟨fun _ ↦ 1, rfl, (emptyCode.timeBoundedBy_iff_evalSteps _).mpr fun w ↦ ?_⟩
  simpa using emptyCode_halted w

-- A fractional bound below one already fails on the empty input.
example : ¬emptyCode.TimeBoundedBy (fun _ ↦ ⟨(1 : ℝ) / 2, by norm_num⟩) := by
  intro h
  have he := (emptyCode.timeBoundedBy_iff_evalSteps _).mp h []
  have hf : ⌊((1 : ℝ) / 2)⌋₊ = 0 := by norm_num
  change (emptyCode.evalSteps [] ⌊((1 : ℝ) / 2)⌋₊).isSome at he
  rw [hf] at he
  exact (by decide : ¬(emptyCode.evalSteps [] 0).isSome) he

end CSLibExtTest.Computability.Machines.Turing.TimeBoundVerification
