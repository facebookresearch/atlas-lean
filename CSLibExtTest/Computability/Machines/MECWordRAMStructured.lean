/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.MECWordRAMStructured

/-! # Tests for structured programs on the coverage MEC word RAM -/

namespace CSLibExtTest.Computability.Machines.MECWordRAMStructured

open Cslib.Computability.Machines.MECWordRAM Cslib.Computability.Machines.MECWordRAM.Structured

private def noInput : InputField → ℕ → ℕ → ℕ := fun _ _ _ => 0

private def start : State := ⟨fun _ => 0, fun _ => 0⟩

-- `r0 := 5; r1 := 7; r2 := r0 + r1; mem[r0] := r2`: four instructions, no loop.
private def straight : Stmt :=
  .seq (.lit 0 5) (.seq (.lit 1 7) (.seq (.arith 2 .add 0 1) (.store 0 2)))

-- Counts register `0` down from `3` in steps of register `3 = 1`.
private def countDown : Stmt :=
  .seq (.lit 0 3) (.seq (.lit 3 1) (.loop 0 (.arith 0 .sub 0 3)))

-- The compiled code has `size` instructions.
example (p : Stmt) (pc : ℕ) : (p.compile pc).length = p.size := Stmt.length_compile p pc
example : (straight.compile 0).length = 4 := by decide
example : (countDown.compile 7).length = countDown.size := by decide
example : countDown.size = 5 := by decide

-- Loop-freeness is decided both ways.
example : straight.LoopFree := by decide
example : ¬ countDown.LoopFree := by decide
example : (Stmt.ite 0 straight .skip).LoopFree := by decide

-- The final state and the step count of a loop-free statement.
example : (straight.eval 16 noInput start).regs 2 = 12 := by decide
example : (straight.eval 16 noInput start).mem 5 = 12 := by decide
example : straight.steps 16 noInput start = 4 := by decide
-- Values are reduced modulo the word range.
example : (straight.eval 8 noInput start).regs 2 = 4 := by decide
-- A branch takes its first arm when the tested register is nonzero.
example : ((Stmt.ite 0 (.lit 1 1) (.lit 1 2)).eval 16 noInput ⟨fun _ => 3, fun _ => 0⟩).regs 1 =
    1 := by decide
example : ((Stmt.ite 0 (.lit 1 1) (.lit 1 2)).eval 16 noInput start).regs 1 = 2 := by decide

-- `eval` and `steps` describe an execution of a loop-free statement.
example : Exec 16 noInput straight start (straight.eval 16 noInput start)
    (straight.steps 16 noInput start) :=
  exec_eval 16 noInput straight (by decide) start

-- Compiled runs: the straight-line program halts after its four instructions and the halt.
example : (run 16 (straight.compile 0 ++ [.halt]) noInput 5).halted = true := by decide
example : (run 16 (straight.compile 0 ++ [.halt]) noInput 5).memory 5 = 12 := by decide
example : (run 16 (straight.compile 0 ++ [.halt]) noInput 5).pc = straight.size := by decide
-- The loop runs three times and leaves register `0` at `0`.
example : (run 16 (countDown.compile 0 ++ [.halt]) noInput 40).halted = true := by decide
example : (run 16 (countDown.compile 0 ++ [.halt]) noInput 40).registers 0 = 0 := by decide

end CSLibExtTest.Computability.Machines.MECWordRAMStructured
