/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ThreeBitAccumulator

/-!
# Tests for the three-bit accumulator

The worked example of adding binary `101` to `110`, holding with the same operand, reset taking
priority over enable, and every one of the 256 combinations of word, operand, reset and enable
against the table read on unsigned values.
-/

namespace Cslib.ThreeBitAccumulator

-- Adding `101` to `110` gives the four-bit sum `1011`; the word keeps the low bits `011`.
example : step 0b110#3 false true 0b101#3 = 0b011#3 := by decide

-- Holding with operand `101` leaves `110` unchanged.
example : step 0b110#3 false false 0b101#3 = 0b110#3 := by decide

-- Reset wins with enable high or low.
example : step 0b110#3 true true 0b101#3 = 0#3 := by decide
example : step 0b110#3 true false 0b101#3 = 0#3 := by decide

-- The table on unsigned values, for every word, operand, reset and enable.
example : ∀ a x : BitVec 3, ∀ r e : Bool,
    (step a r e x).toNat =
      if r then 0 else if e then (a.toNat + x.toNat) % 8 else a.toNat := by
  decide

end Cslib.ThreeBitAccumulator
