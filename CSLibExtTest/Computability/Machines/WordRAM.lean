/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.WordRAM

/-! # Fixed-width operations, address bounds and instruction steps -/

namespace Cslib.WordRAM.Tests

private abbrev cfg : Config := ⟨3, 5, 2, by decide, by decide⟩
private def w (n : Nat) : Word 3 := wordOfNat 3 n
private def value (x : Option (Word 3)) : Option Nat := x.map Fin.val

example : value (BinaryOp.add.eval (w 7) (w 1)) = some 0 ∧
    value (BinaryOp.sub.eval (w 0) (w 1)) = some 7 ∧
    value (BinaryOp.mul.eval (w 5) (w 3)) = some 7 := by decide

example : value (BinaryOp.div.eval (w 7) (w 2)) = some 3 ∧
    value (BinaryOp.rem.eval (w 7) (w 2)) = some 1 ∧
    value (BinaryOp.div.eval (w 7) (w 0)) = none ∧
    value (BinaryOp.rem.eval (w 7) (w 0)) = none := by decide

example : value (BinaryOp.bitAnd.eval (w 5) (w 3)) = some 1 ∧
    value (BinaryOp.bitOr.eval (w 5) (w 3)) = some 7 ∧
    value (BinaryOp.bitXor.eval (w 5) (w 3)) = some 6 := by decide

example : value (BinaryOp.shiftLeft.eval (w 5) (w 1)) = some 2 ∧
    value (BinaryOp.shiftRight.eval (w 5) (w 1)) = some 2 ∧
    value (BinaryOp.shiftLeft.eval (w 7) (w 3)) = some 0 ∧
    value (BinaryOp.shiftRight.eval (w 7) (w 3)) = some 0 := by decide

example : value ((BinaryOp.compare .lt).eval (w 7) (w 0)) = some 0 ∧
    value ((BinaryOp.compare .le).eval (w 7) (w 7)) = some 1 := by decide

example : (cfg.address 4).val = 4 ∧ cfg.index? (w 5) = none := by decide

private def initial : State cfg :=
  ⟨0, fun i => if i.val = 3 then w 7 else w 6, fun _ => w 0⟩

private def program : List (Instruction cfg) :=
  [.load 0 (.imm (w 3)), .binary .add 0 (.reg 0) (.imm (w 1)), .store (.imm (w 4)) (.reg 0),
    .branch .eq (.reg 0) (.imm (w 0)) 4 6, .halt]

-- The fourth step branches to the halt marker. Only the specified cell was changed.
example : (runFor program 4 initial).map
    (fun s => (halted program s, (s.memory 4).val, (s.memory 3).val, (s.memory 0).val)) =
    some (true, 0, 7, 6) := by decide

example : (runFor program 3 initial).map (halted program) = some false ∧
    (runFor program 5 initial).isNone = true := by decide

example : (step [.load 0 (.imm (w 5))] initial).isNone = true ∧
    (step [.binary .div 0 (.imm (w 7)) (.imm (w 0))] initial).isNone = true ∧
    halted ([] : List (Instruction cfg)) initial = false := by decide

example : (step [.complement 1 (.imm (w 5))] initial).map (fun s => (s.regs 1).val) =
    some 2 := by decide

example : LogarithmicWordSize Nat.log2 := ⟨1, 2, le_rfl, fun _ _ => by simp⟩

-- Neither branch target is the fall-through PC (1); that slot would instead fault on division.
private def branchProgram : List (Instruction cfg) :=
  [.branch .eq (.reg 0) (.imm (w 0)) 3 8,
    .binary .div 1 (.imm (w 1)) (.imm (w 0)), .halt, .halt]

private def branchHalt : State cfg := { initial with pc := 3 }
private def faultInput : State cfg := { initial with regs := fun _ => w 1 }
private def branchFault : State cfg := { faultInput with pc := 8 }

example : RunningTime branchProgram initial 1 := ⟨branchHalt, rfl, rfl⟩

-- The false branch itself succeeds; only the next fetch fails, and PC 8 is not a halt.
example : runFor branchProgram 1 faultInput = some branchFault ∧
    step branchProgram branchFault = none ∧
    halted branchProgram branchFault = false ∧
    runFor branchProgram 2 faultInput = none := ⟨rfl, rfl, rfl, rfl⟩

example : ¬ RunningTime branchProgram faultInput 1 := by
  rintro ⟨finish, hrun, hhalt⟩
  have heq : finish = branchFault := Option.some.inj (hrun.symm.trans
    (show runFor branchProgram 1 faultInput = some branchFault from rfl))
  subst finish
  change false = true at hhalt
  cases hhalt

private def haltNow : List (Instruction cfg) := [.halt]

example : RunningTime haltNow initial 0 := ⟨initial, rfl, rfl⟩

example : runFor haltNow 1 initial = none ∧ runFor branchProgram 2 initial = none := ⟨rfl, rfl⟩

example : ((BinaryOp.compare .eq).eval (wordOfNat 0 0) (wordOfNat 0 0)).map Fin.val =
    some 0 := by decide

end Cslib.WordRAM.Tests
