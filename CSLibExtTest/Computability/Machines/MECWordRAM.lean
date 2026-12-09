/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.MECWordRAM

/-! # Tests for the coverage-parameterized MEC word RAM -/

namespace CSLibExtTest.Computability.Machines.MECWordRAM

open Cslib.Computability.Machines.MECWordRAM

private def prog : List Instruction :=
  [.literal 0 5, .literal 1 7, .arithmetic 2 .add 0 1, .store 0 2, .halt]

-- Values written are reduced modulo the word range.
example : (run 16 prog (fun _ _ _ => 0) 3).registers 2 = 12 := by decide
example : (run 8 prog (fun _ _ _ => 0) 3).registers 2 = 4 := by decide

-- The store writes register `2` at the address held in register `0`, and `halt` stops the run.
example : (run 16 prog (fun _ _ _ => 0) 5).memory 5 = 12 := by decide
example : (run 16 prog (fun _ _ _ => 0) 5).halted = true := by decide
example : (run 16 prog (fun _ _ _ => 0) 9).pc = 4 := by decide

-- Input reads use the site and slot held in two registers.
private def readRows : InputField → ℕ → ℕ → ℕ
  | .rowCount, _, _ => 3
  | _, _, _ => 0

example : (step 16 [.input 0 .rowCount 1 1] readRows initial).registers 0 = 3 := by decide

end CSLibExtTest.Computability.Machines.MECWordRAM
