/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareRootFiveModEight

open MathlibExt.NumberTheory

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

-- Four at thirteen takes the correction branch; the corrected root squares to four.
example : (2 ^ ((13-1)/4) * 4 ^ ((13+3)/8) : ZMod 13)^2 = 4 := by decide +kernel

#print axioms square_root_five_mod_eight
