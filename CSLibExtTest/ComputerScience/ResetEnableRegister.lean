/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ResetEnableRegister

/-!
# Tests for the reset-enable register

The three rows of the logic table on a 4-bit word, reset taking priority over enable, and a run
whose clock rises on every odd step: data is loaded only on rising edges, and a reset pulse
between sampling edges leaves the word unchanged.
-/

namespace Cslib.ResetEnableRegister

-- Reset wins even when enable is high and the data word is nonzero.
example : next 0x5#4 true true 0xA#4 = 0#4 := by decide
example : next 0x5#4 true false 0xA#4 = 0#4 := by decide
example : next 0x5#4 false true 0xA#4 = 0xA#4 := by decide
example : next 0x5#4 false false 0xA#4 = 0x5#4 := by decide

/-- A clock that is low on even steps and high on odd steps. -/
private def clk : Nat → Bool := fun n => n % 2 == 1

private def dataN : Nat → BitVec 4 := fun n => BitVec.ofNat 4 n

example : risingEdge clk 0 = true := by decide
example : risingEdge clk 1 = false := by decide

-- Loads on the edges from 0 to 1 and from 2 to 3, and holds in between.
example : run clk (fun _ => false) (fun _ => true) dataN 0xF#4 0 = 0xF#4 := by decide
example : run clk (fun _ => false) (fun _ => true) dataN 0xF#4 1 = 1#4 := by decide
example : run clk (fun _ => false) (fun _ => true) dataN 0xF#4 2 = 1#4 := by decide
example : run clk (fun _ => false) (fun _ => true) dataN 0xF#4 3 = 3#4 := by decide

-- A reset that is high only at step 2, between sampling edges, does not clear the word.
example : run clk (fun n => n == 2) (fun _ => false) dataN 0xF#4 4 = 0xF#4 := by decide

-- A reset sampled on an edge clears the word even with enable high.
example : run clk (fun n => n == 3) (fun _ => true) dataN 0xF#4 3 = 0#4 := by decide

-- With enable low and no reset, the word holds whatever the data bus carries.
example : run clk (fun _ => false) (fun _ => false) dataN 0x7#4 5 = 0x7#4 := by decide

end Cslib.ResetEnableRegister
