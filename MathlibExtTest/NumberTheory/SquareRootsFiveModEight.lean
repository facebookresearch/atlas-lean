/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareRootsFiveModEight

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

-- The two different branches at p=13 recover the full root sets for 3 and 4.
example (x : ZMod 13) : x ^ 2 = 3 ↔ x = 9 ∨ x = -9 := by
  have h := (ZMod.sq_eq_iff_five_mod_eight (p := 13) (a := 3) (by decide) (by decide)
    (by decide +kernel)).2 x
  convert h using 1
  decide +revert +kernel

example (x : ZMod 13) : x ^ 2 = 4 ↔ x = 11 ∨ x = -11 := by
  have h := (ZMod.sq_eq_iff_five_mod_eight (p := 13) (a := 4) (by decide) (by decide)
    (by decide +kernel)).2 x
  convert h using 1
  decide +revert +kernel
