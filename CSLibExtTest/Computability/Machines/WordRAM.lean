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

end Cslib.WordRAM.Tests
