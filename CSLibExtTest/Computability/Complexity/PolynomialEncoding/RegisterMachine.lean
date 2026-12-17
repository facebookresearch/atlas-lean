/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.RegisterMachine

/-!
# Tests of the register machines

The size of a state is the longest register, and a program updates all registers at once.
-/

open Cslib.Complexity.PolynomialEncoding.Fueled

-- The longest register of a state.
example : (⟨[true], [], [], [], [], [], [], [false, true]⟩ : R8).mx = 2 := by decide

-- A program that copies register `1` into register `0` and leaves the other registers alone.
private def copyProg : ℕ → E
  | 0 => .reg 1
  | i => .reg i

example : runStep copyProg ⟨[], [true], [], [], [], [], [], []⟩ =
    ⟨[true], [true], [], [], [], [], [], []⟩ := rfl

-- The head and the tail of a register.
example : (E.head (.reg 0)).eval ⟨[true, false], [], [], [], [], [], [], []⟩ = [true] := rfl

example : (E.tail (.reg 0)).eval ⟨[true, false], [], [], [], [], [], [], []⟩ = [false] := rfl
