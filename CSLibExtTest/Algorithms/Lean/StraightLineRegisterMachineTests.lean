/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StraightLineRegisterMachine
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the straight-line register machine

A two-update program over `ZMod 7` that loads `3` into register `0` and adds register `0` to
itself into register `1` leaves `6` in register `1`; and the linear convolution of `(1, 1)` with
itself over `ZMod 5` is `(1, 2, 1)`.
-/

namespace CSLibExtTest.StraightLineRegisterMachine

open Cslib.Algorithms.Lean.StateConvolutionFixedSuffix

/-- Loading `3` and doubling it gives `6` over `ZMod 7`. -/
example : execList (fun _ => (0 : ZMod 7)) [.const 0 3, .add 1 0 0] 1 = 6 := by
  decide

/-- The linear convolution of `(1, 1)` with itself over `ZMod 5` is `(1, 2, 1)`. -/
example : linConv (n := 2) (p := 5) ![1, 1] ![1, 1] = ![1, 2, 1] := by
  decide

end CSLibExtTest.StraightLineRegisterMachine
